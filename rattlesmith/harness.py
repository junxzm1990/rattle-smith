"""Running the toolchains and classifying what comes back.

Four judges, in increasing order of what they can catch:

  the oracle   this generator built the program from its specification, so it
               knows the answer; no voting is needed
  rustc        the same program compiled as Rust, at -O0 with overflow checks
               on and at -O3; it is both a second opinion and a check on our
               own interval analysis
  rattle       the compiler under test: does it build, does it prove, and does
               the executable print the right number
  the mutants  programs that must be rejected (see mutate.py)
"""

from __future__ import annotations

import hashlib
import json
import os
import re
import shutil
import subprocess
from dataclasses import dataclass, field
from typing import Dict, List, Optional, Sequence

OK = "OK"
GEN_BUG = "GEN_BUG"
OPT_DIVERGENCE = "OPT_DIVERGENCE"
OVERFLOW_PANIC = "OVERFLOW_PANIC"
BUILD_FAIL = "BUILD_FAIL"
PROOF_OPEN = "PROOF_OPEN"
COMPILER_CRASH = "COMPILER_CRASH"
RUN_MISMATCH = "RUN_MISMATCH"
RUN_CRASH = "RUN_CRASH"
UNSOUND = "UNSOUND"
O3_DIVERGENCE = "O3_DIVERGENCE"
# The Rust twin is built by rustc, and rustc has bugs of its own. When -O0
# agrees with the oracle and only -O3 disagrees, the generator and the oracle
# have been vindicated by the -O0 run: what is wrong is the compilation of the
# twin, which says nothing about Rattle. Calling that GEN_BUG sends you looking
# for a bug in this project, and counting it as a finding overstates what the
# campaign found.
TWIN_OPT_BUG = "TWIN_OPT_BUG"
SKIPPED = "SKIPPED"

# Which outcomes are worth keeping a directory for.
FINDINGS = (GEN_BUG, OPT_DIVERGENCE, OVERFLOW_PANIC, BUILD_FAIL, PROOF_OPEN,
            COMPILER_CRASH, RUN_MISMATCH, RUN_CRASH, UNSOUND, O3_DIVERGENCE,
            TWIN_OPT_BUG)


@dataclass
class Step:
    name: str
    outcome: str
    detail: str = ""
    command: str = ""
    seconds: float = 0.0
    # The whole output, kept beside a finding. `detail` is only its tail.
    log: str = ""
    # Goal names parsed out of a rejection, when there were any.
    goals: List[str] = field(default_factory=list)

    @property
    def interesting(self) -> bool:
        return self.outcome in FINDINGS


@dataclass
class Report:
    seed: int
    crate: str
    directory: str
    steps: List[Step] = field(default_factory=list)
    # Where this report's crates actually live, which is the shared workspace
    # during a campaign rather than `directory`.
    crates: List[str] = field(default_factory=list)

    @property
    def outcome(self) -> str:
        for step in self.steps:
            if step.interesting:
                return step.outcome
        return OK if self.steps else SKIPPED

    @property
    def first_finding(self) -> Optional[Step]:
        for step in self.steps:
            if step.interesting:
                return step
        return None

    def fingerprint(self) -> str:
        step = self.first_finding
        if step is None:
            return "clean"
        return "{}:{}".format(step.outcome, _digest(step.detail))

    @property
    def goals(self) -> List[str]:
        found: List[str] = []
        for step in self.steps:
            for goal in step.goals:
                if goal not in found:
                    found.append(goal)
        return found

    def as_dict(self) -> dict:
        return {
            "seed": self.seed, "crate": self.crate, "dir": self.directory,
            "outcome": self.outcome, "fingerprint": self.fingerprint(),
            "goals": self.goals,
            "crates": self.crates,
            "steps": [{k: v for k, v in vars(s).items() if k != "log"}
                      for s in self.steps],
        }


_NOISE = re.compile(r"(/[^\s:]+(:\d+)*|\b0x[0-9a-f]+|\b\d{3,}\b|rsmith_[0-9a-f]+)")


def _digest(detail: str) -> str:
    lines = [_NOISE.sub("#", line.strip()) for line in detail.splitlines()
             if line.strip() and not line.strip().startswith(("Loading", "Analyzing",
                                                              "INFO:", "Computing"))]
    return hashlib.sha1("\n".join(lines[:4]).encode()).hexdigest()[:12]


@dataclass
class Shell:
    code: int
    out: str
    err: str
    seconds: float
    timed_out: bool = False

    @property
    def text(self) -> str:
        return (self.out + "\n" + self.err).strip()


def run(command: Sequence[str], cwd: Optional[str] = None, timeout: int = 900,
        env: Optional[Dict[str, str]] = None) -> Shell:
    import time
    started = time.time()
    try:
        done = subprocess.run(list(command), cwd=cwd, timeout=timeout,
                              capture_output=True, text=True,
                              env=dict(os.environ, **(env or {})))
        return Shell(done.returncode, done.stdout, done.stderr, time.time() - started)
    except subprocess.TimeoutExpired as expired:
        return Shell(-9, expired.stdout or "", expired.stderr or "",
                     time.time() - started, timed_out=True)
    except FileNotFoundError as missing:
        return Shell(127, "", str(missing), time.time() - started)


# ---------------------------------------------------------------------------
# Tool discovery
# ---------------------------------------------------------------------------


def _which(name: str) -> Optional[str]:
    """`shutil.which`, plus the places a user install lands.

    A non-interactive ssh session often has a PATH without ~/.local/bin, which
    is exactly where bazelisk goes.
    """
    found = shutil.which(name)
    if found:
        return found
    for folder in ("~/.local/bin", "~/bin", "~/.cargo/bin"):
        candidate = os.path.join(os.path.expanduser(folder), name)
        if os.access(candidate, os.X_OK):
            return candidate
    return None


def tools(rattle_root: str) -> Dict[str, Optional[str]]:
    # Bazel's rules run `build/rattle` itself (`//bazel:rattle` defaults to
    # `//:bootstrapped`, which copies that file), so bazel alone builds
    # nothing: the bootstrap has to have finished.
    rattle = os.path.join(rattle_root, "build", "rattle")
    return {
        "rustc": _which("rustc"),
        "bazel": _which("bazel") or _which("bazelisk"),
        "rattle": rattle if os.path.exists(rattle) else None,
        "qemu": _which("qemu-x86_64"),
    }


def host_runs_x86_linux() -> bool:
    import platform
    return platform.system() == "Linux" and platform.machine() in ("x86_64", "AMD64")


def runner_for(found: Dict[str, Optional[str]],
               policy: str = "auto") -> Optional[List[str]]:
    """How to run an x86-64 Linux executable here, or None if we cannot.

    Returning a list with a `None` in it was a real bug: with `--run always` on
    a machine with neither the right architecture nor qemu, the driver built a
    command out of nothing and threw, which took the whole campaign worker with
    it.
    """
    if policy == "never":
        return None
    if host_runs_x86_linux():
        return []
    if found.get("qemu"):
        return [found["qemu"]]
    # `always` means the caller insists, so hand back a bare command and let it
    # fail honestly rather than inventing a runner.
    return [] if policy == "always" else None


# ---------------------------------------------------------------------------
# The twin: the same program, compiled as Rust
# ---------------------------------------------------------------------------

_PANIC = re.compile(r"attempt to (add|subtract|multiply|shift|divide)")


def twin(directory: str, expected: str, rustc: str, timeout: int = 120) -> List[Step]:
    steps: List[Step] = []
    source = os.path.join(directory, "twin", "main.rs")
    outputs = []
    for label, flags in (("debug", ["-C", "opt-level=0", "-C", "debug-assertions=on"]),
                         ("release", ["-C", "opt-level=3", "-C", "debug-assertions=off"])):
        binary = os.path.join(directory, "twin", "bin_" + label)
        built = run([rustc, "--edition", "2021"] + flags + ["-o", binary, source],
                    timeout=timeout)
        if built.code != 0:
            # A rejection comes with a diagnostic. A nonzero exit and *nothing*
            # on stderr is the toolchain dying -- killed, out of memory, or the
            # host going away mid-build -- which says nothing about the
            # program. Campaign 8 filed a `GEN_BUG` of exactly this shape when
            # its host stopped answering: "rustc rejected the twin:" with an
            # empty message, and the same twin compiled cleanly afterwards and
            # printed precisely what the oracle predicted. Calling that a
            # generator bug sends you looking for a bug in the wrong place.
            empty = not built.text.strip()
            steps.append(Step("rustc:" + label,
                              SKIPPED if empty else GEN_BUG,
                              ("rustc produced no diagnostic and no binary, so "
                               "the toolchain did not finish -- this is not a "
                               "verdict on the program"
                               if empty else
                               "rustc rejected the twin:\n" + built.text),
                              "{} {}".format(rustc, " ".join(flags)), built.seconds))
            return steps
        ran = run([binary], timeout=timeout)
        if ran.code != 0:
            outcome = OVERFLOW_PANIC if _PANIC.search(ran.text) else RUN_CRASH
            steps.append(Step("twin:" + label, outcome,
                              "exit {}\n{}".format(ran.code, ran.text), binary, ran.seconds))
            return steps
        outputs.append((label, ran.out))
        if ran.out != expected:
            # Which of the two is wrong depends on whether -O0 already agreed.
            # If it did, the generator and the oracle are settled and the fault
            # is in how rustc compiled the twin at -O3. That is how the LLVM
            # loop-vectorizer wrong-lane bug surfaced here -- a known bug, and
            # one that will keep recurring on x86-64 for as long as the
            # installed rustc carries it, so it must not keep being filed as a
            # bug in this project.
            agreed_at_o0 = any(lbl == "debug" and out == expected
                               for lbl, out in outputs[:-1])
            steps.append(Step(
                "twin:" + label,
                TWIN_OPT_BUG if agreed_at_o0 else GEN_BUG,
                ("the oracle and the twin agree at -O0 and disagree at -O3, so "
                 "rustc miscompiled the twin: oracle said {!r}, -O3 printed "
                 "{!r}. This is a rustc/LLVM bug, not a Rattle one and not a "
                 "generator one."
                 if agreed_at_o0 else
                 "oracle said {!r}, the Rust twin printed {!r}").format(
                    expected, ran.out),
                binary, ran.seconds))
            return steps
        steps.append(Step("twin:" + label, OK, "", binary, ran.seconds))
    if len(outputs) == 2 and outputs[0][1] != outputs[1][1]:
        steps.append(Step("twin:levels", OPT_DIVERGENCE,
                          "-O0 printed {!r}, -O3 printed {!r}".format(
                              outputs[0][1], outputs[1][1])))
    return steps


# ---------------------------------------------------------------------------
# The compiler under test
# ---------------------------------------------------------------------------

# What an open goal looks like in the output. The compiler prints each goal
# with the facts it may use, and the skill says to filter with
# `grep -E '^error|^    goal'`, so that is the shape we look for first. The
# other patterns are there because the exact spelling is not something we have
# seen yet, and a finding that drops the goal name is nearly useless.
_GOAL_PATTERNS = (
    re.compile(r"^\s*goal\s+([A-Za-z0-9_.\-]+)", re.MULTILINE),
    re.compile(r"\b([A-Za-z0-9_]+-(?:needs|goal|given))\b"),
    re.compile(r"open goal[: ]+([A-Za-z0-9_.\-]+)", re.IGNORECASE),
    re.compile(r"\bcannot prove[: ]+([A-Za-z0-9_.\-]+)", re.IGNORECASE),
    re.compile(r"(known\.[A-Za-z0-9_.\-]+)"),
)


def parse_goals(text: str) -> List[str]:
    """Every goal name we can recognise in a rejection, in order, deduplicated."""
    found: List[str] = []
    for pattern in _GOAL_PATTERNS:
        for match in pattern.findall(text):
            name = match if isinstance(match, str) else match[0]
            if name and name not in found:
                found.append(name)
    return found


_CRASH = re.compile(r"panicked at|internal compiler error|SIGSEGV|SIGILL|"
                    r"assertion failed|thread '.*' panicked|Segmentation fault")
_GOALS = re.compile(r"^\s*goal\b|open goal|cannot prove|unsolved|does not check|"
                    r"proof .*(failed|incomplete)", re.MULTILINE | re.IGNORECASE)


def _with_log(step: Step, shell: Shell) -> Step:
    step.log = shell.text
    step.goals = parse_goals(shell.text)
    step.seconds = shell.seconds
    return step


def classify_build(shell: Shell, expect: str = "accept") -> Step:
    return _with_log(_classify_build(shell, expect), shell)


def _classify_build(shell: Shell, expect: str = "accept") -> Step:
    if shell.timed_out:
        return Step("rattle:build", COMPILER_CRASH,
                    "timed out after {:.0f}s\n{}".format(shell.seconds, shell.text[-4000:]))
    if shell.code == 127:
        return Step("rattle:build", SKIPPED, shell.text)
    accepted = shell.code == 0
    if expect == "reject":
        if accepted:
            return Step("rattle:build", UNSOUND,
                        "the compiler accepted a program that must be rejected")
        if _CRASH.search(shell.text):
            return Step("rattle:build", COMPILER_CRASH, shell.text[-4000:])
        if _GOALS.search(shell.text):
            return Step("rattle:build", OK, "rejected on a proof goal, as it should be")
        # It was rejected, but not for the reason we asked about. A canary that
        # fails to parse proves nothing about the prover, so say so rather than
        # quietly counting it as a pass.
        return Step("rattle:build", BUILD_FAIL,
                    "rejected, but not on a proof goal -- the mutant may not be "
                    "testing what it was meant to:\n" + shell.text[-3000:])
    if accepted:
        return Step("rattle:build", OK, "", seconds=shell.seconds)
    if _CRASH.search(shell.text):
        return Step("rattle:build", COMPILER_CRASH, shell.text[-4000:])
    if _GOALS.search(shell.text):
        return Step("rattle:build", PROOF_OPEN, shell.text[-4000:])
    return Step("rattle:build", BUILD_FAIL, shell.text[-4000:])


def build_with_bazel(directory: str, crate: str, bazel: str,
                     timeout: int = 1800, expect: str = "accept",
                     package: str = "") -> Step:
    """Builds `//PACKAGE:crate` from `directory`, the workspace root."""
    label = "//{}:{}".format(package, crate)
    shell = run([bazel, "build", label], cwd=directory, timeout=timeout)
    step = classify_build(shell, expect)
    step.command = "cd {} && bazel build {}".format(directory, label)
    return step


def build_with_rattle(directory: str, rattle: str, timeout: int = 1800,
                      expect: str = "accept") -> Step:
    shell = run([rattle, "build"], cwd=directory, timeout=timeout)
    step = classify_build(shell, expect)
    step.command = "rattle build"
    return step


def compare_levels(plain: str, optimized: str, name: str = "rattle:o3") -> Step:
    """The verified backend has to preserve semantics, so these must match."""
    if plain == optimized:
        return Step(name, OK, "")
    return Step(name, O3_DIVERGENCE,
                "the dev build printed {!r} and the O3 build printed {!r}".format(
                    plain, optimized))


def run_binary(path: str, expected: str, runner: Sequence[str] = ()) -> Step:
    shell = run(list(runner) + [path], timeout=300)
    if shell.code != 0:
        return Step("rattle:run", RUN_CRASH, "exit {}\n{}".format(shell.code, shell.text))
    if shell.out != expected:
        return Step("rattle:run", RUN_MISMATCH,
                    "expected {!r}, got {!r}".format(expected, shell.out))
    return Step("rattle:run", OK, "", seconds=shell.seconds)
