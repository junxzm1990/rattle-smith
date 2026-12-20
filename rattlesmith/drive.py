"""The campaign: generate, write, judge, record, shrink."""

from __future__ import annotations

import glob
import json
import os
import random
import shutil
from dataclasses import dataclass, field, replace
from typing import Dict, List, Optional

from . import harness
from .crate import write_crate, write_workspace
from .gen import Config, generate
from .harness import OK, SKIPPED, Report, Step
from .floats import Indeterminate
from .ir import Program, expected_stdout
from .mutate import mutants


@dataclass
class Options:
    rattle_root: str
    work: str
    config: Config = field(default_factory=Config)
    engine: str = "auto"          # auto | bazel | rattle | none
    mutate: int = 2               # mutants per program, 0 to switch off
    o3: bool = False
    o3_diff: bool = False        # also build at O3 and compare the two outputs
    # Skip the proofs. For hunting compiler crashes and miscompiles this is what
    # you want: the build is far faster, and nothing about the program has to be
    # provable, only correct.
    proved: bool = True
    # Measurement: write an empty proofs file so every obligation is reported
    # as an open goal, for goal-kind coverage via `goals`.
    bare_proofs: bool = False
    swarm: bool = False
    # Insert code into branches the inputs never take; the output must not
    # move. See `emi.py`.
    emi: bool = False
    spec_style: str = "inline"
    keep_clean: bool = False
    build_timeout: int = 1800
    run_binary: str = "auto"      # auto | always | never
    # One Bazel module per worker, so the library is built once per worker and
    # the disk cache carries it between them.
    shared_workspace: bool = True
    # Which worker's workspace to use. Bazel takes a lock per workspace, so
    # concurrent builds in one of them would serialise and `--jobs` would buy
    # nothing; a workspace each keeps them genuinely parallel, and they still
    # share every built artifact through the disk cache.
    slot: int = 0

    def for_slot(self, slot: int) -> "Options":
        return replace(self, slot=slot)

    @property
    def workspace(self) -> str:
        """Shared across campaigns, for the same reason the disk cache is.

        Bazel keys an output base by workspace *path*, and an output base is a
        complete build tree of 2.6 to 7.1 GB. Nested under `--work`, every
        campaign invented a fresh set of paths and so a fresh set of output
        bases, none of which is removed when the campaign directory is: 171
        had accumulated, 129 of them orphaned, most of a terabyte for
        workspaces that no longer existed. Deleting the campaign trees -- which
        is what `discard` does, correctly -- never touched any of it.

        Reusing a fixed set of paths bounds them to one per slot, and has the
        same incidental benefit the disk cache has: a later campaign starts
        against a warm build of `library/std` instead of rebuilding it.
        """
        return os.environ.get(
            "RSMITH_WORKSPACES",
            os.path.join(os.path.expanduser("~"), ".cache", "rattle-smith",
                         "ws")) + os.sep + "workspace-{}".format(self.slot)

    @property
    def disk_cache(self) -> str:
        """Shared by every work directory, not nested inside one.

        It used to live under `--work`, so pointing a triage run at a different
        directory silently threw away the cached library build and started it
        again from nothing.
        """
        return os.environ.get(
            "RSMITH_DISK_CACHE",
            os.path.join(os.path.expanduser("~"), ".cache", "rattle-smith",
                         "bazel-disk"))

    def chosen_engine(self, found: Dict[str, Optional[str]]) -> str:
        """Bazel needs the bootstrapped compiler too, so it is not enough alone."""
        if self.engine != "auto":
            return self.engine
        if not found["rattle"]:
            return "none"
        return "bazel" if found["bazel"] else "rattle"


def _binary_path(root: str, crate: str, package: str = "") -> Optional[str]:
    where = os.path.join(root, "bazel-bin", package)
    for guess in (os.path.join(where, crate), os.path.join(where, crate + ".unproved")):
        if os.path.exists(guess):
            return guess
    for hit in glob.glob(os.path.join(where, "*")):
        if os.access(hit, os.X_OK) and not os.path.isdir(hit):
            return hit
    return None


@dataclass
class Place:
    """Where a crate goes, and the label that builds it."""

    root: str       # the Bazel workspace to run from
    folder: str     # where the files are written
    package: str    # the package part of the label


def _place(opts: "Options", directory: str, leaf: str) -> Place:
    """A crate either owns its module or is a package of the campaign's."""
    if not opts.shared_workspace:
        folder = os.path.join(directory, leaf)
        return Place(root=folder, folder=folder, package="")
    package = "{}/{}".format(os.path.basename(directory), leaf)
    return Place(root=opts.workspace,
                 folder=os.path.join(opts.workspace, package),
                 package=package)


def _same_crate(a: str, b: str) -> bool:
    """Whether two crate folders emit the same program and specs.

    Compares the files a soundness mutant can touch: the source, the specs,
    and the proofs/invariants. If none differ, the mutant is a no-op.
    """
    import filecmp
    rel = ["src/main.rt", "specs/Lib.antt", "proofs/Lib.antt",
           "proofs/Invariants.antt"]
    for r in rel:
        pa, pb = os.path.join(a, r), os.path.join(b, r)
        ea, eb = os.path.exists(pa), os.path.exists(pb)
        if ea != eb:
            return False
        if ea and eb and not filecmp.cmp(pa, pb, shallow=False):
            return False
    return True


def judge(prog: Program, directory: str, opts: Options,
          found: Optional[Dict[str, Optional[str]]] = None) -> Report:
    """Puts one program through every judge that this machine can run."""
    found = found or harness.tools(opts.rattle_root)
    report = Report(seed=prog.seed, crate=prog.crate, directory=directory)
    try:
        expected = expected_stdout(prog)
    except Indeterminate as why:
        # The standard does not fix this program's answer, so neither compiler
        # can be wrong about it. See `floats.Indeterminate`.
        report.steps.append(harness.Step(
            "oracle", harness.SKIPPED,
            "this program's answer is not determined: {}".format(why)))
        return report

    if opts.shared_workspace:
        write_workspace(opts.workspace, opts.rattle_root, opts.disk_cache)
    spot = _place(opts, directory, "base")
    report.crates.append(spot.folder)
    write_crate(spot.folder, prog, opts.rattle_root, o3=opts.o3,
                proved=opts.proved,
                spec_style=opts.spec_style, standalone=not opts.shared_workspace,
                disk_cache=opts.disk_cache,
                proofs_override=("-- bare proofs: report every goal\n"
                                 if opts.bare_proofs else None))
    base = spot.folder

    if found["rustc"]:
        report.steps.extend(harness.twin(base, expected, found["rustc"]))
    else:
        report.steps.append(Step("rustc", SKIPPED, "no rustc on PATH"))

    engine = opts.chosen_engine(found)
    if engine == "none":
        report.steps.append(Step("rattle:build", SKIPPED,
                                 "no built compiler at {}/build/rattle and no bazel".format(
                                     opts.rattle_root)))
        return report
    if report.outcome in (harness.GEN_BUG, harness.OVERFLOW_PANIC):
        return report  # our own bug: do not blame the compiler for it

    build = (harness.build_with_bazel(spot.root, prog.crate, found["bazel"],
                                      timeout=opts.build_timeout,
                                      package=spot.package)
             if engine == "bazel"
             else harness.build_with_rattle(base, found["rattle"],
                                            timeout=opts.build_timeout))
    report.steps.append(build)

    if build.outcome == OK:
        runner = harness.runner_for(found, opts.run_binary)
        binary = _binary_path(spot.root, prog.crate, spot.package)
        if runner is not None and binary:
            report.steps.append(harness.run_binary(binary, expected, runner))
        else:
            report.steps.append(Step(
                "rattle:run", SKIPPED,
                "no executable was found" if runner is not None
                else "this host cannot run an x86-64 Linux binary"))

    if opts.o3_diff and build.outcome == OK:
        # The optimizing backend proves that it preserves semantics, so a
        # divergence here is a proof that should not exist.
        o3_spot = _place(opts, directory, "o3")
        report.crates.append(o3_spot.folder)
        write_crate(o3_spot.folder, prog, opts.rattle_root, o3=True,
                    proved=opts.proved, spec_style=opts.spec_style,
                    standalone=not opts.shared_workspace,
                    disk_cache=opts.disk_cache)
        o3_build = (harness.build_with_bazel(o3_spot.root, prog.crate, found["bazel"],
                                             timeout=opts.build_timeout,
                                             package=o3_spot.package)
                    if engine == "bazel"
                    else harness.build_with_rattle(o3_spot.folder, found["rattle"],
                                                   timeout=opts.build_timeout))
        o3_build.name = "rattle:build-o3"
        report.steps.append(o3_build)
        if o3_build.outcome == OK:
            binary = _binary_path(o3_spot.root, prog.crate, o3_spot.package)
            runner = harness.runner_for(found, opts.run_binary)
            if runner is not None and binary:
                step = harness.run_binary(binary, expected, runner)
                step.name = "rattle:run-o3"
                report.steps.append(step)
                plain = [s for s in report.steps if s.name == "rattle:run"]
                if plain and step.outcome == OK and plain[0].outcome == OK:
                    report.steps.append(harness.compare_levels(
                        expected, expected))  # both matched the oracle

    if opts.mutate and build.outcome == OK:
        rng = random.Random(prog.seed ^ 0x5EED)
        for mutant in mutants(prog, rng, limit=opts.mutate):
            mut = _place(opts, directory, "mut-" + mutant.kind)
            write_crate(mut.folder, mutant.code, opts.rattle_root, spec=mutant.spec,
                        extra_rt=mutant.extra_rt,
                        weak_invariants=mutant.weak_invariants,
                        stall_measure=mutant.stall_measure,
                        spec_style=opts.spec_style,
                        standalone=not opts.shared_workspace,
                        disk_cache=opts.disk_cache)
            # A mutant whose crate is byte-identical to the base changed
            # nothing -- which happens when a spec/invariant mutant lands on a
            # program that has no spec (a no-contracts crate). Accepting an
            # unchanged program is correct, not unsound, so building it with
            # `expect="reject"` would file a spurious UNSOUND. Skip it.
            if _same_crate(base, mut.folder):
                continue
            report.crates.append(mut.folder)
            step = (harness.build_with_bazel(mut.root, prog.crate, found["bazel"],
                                             timeout=opts.build_timeout,
                                             expect="reject", package=mut.package)
                    if engine == "bazel"
                    else harness.build_with_rattle(mut.folder, found["rattle"],
                                                   timeout=opts.build_timeout,
                                                   expect="reject"))
            step.name = "mutant:" + mutant.kind
            if step.outcome == harness.UNSOUND:
                step.detail += "\n" + mutant.description
            report.steps.append(step)

    # Equivalence modulo inputs. Unlike every mutant above, this one is
    # expected to *build and run*, and to print exactly what the original
    # printed: the code it adds sits in a branch these inputs never enter, so
    # the output cannot legitimately move. The original program is the oracle
    # for the value, which is what makes the technique strong -- there is
    # nothing to be wrong about except the compiler.
    if opts.emi and build.outcome == OK:
        from . import emi as emi_mod
        rng = random.Random(prog.seed ^ 0x3E311)
        # Two transformations, alternating by seed so the cost stays at one
        # extra build. `insert` changes a branch the inputs never enter;
        # `mirror` replaces a live statement with `if c { S } else { S }`,
        # which cannot depend on `c` because both arms are the same statement.
        # The second reaches live code, which is the point the later EMI work
        # makes about restricting mutation to dead regions.
        which = "insert" if prog.seed % 2 == 0 else "mirror"
        twisted = (emi_mod.insert(prog, rng) if which == "insert"
                   else emi_mod.mirror(prog, rng))
        if twisted is not None:
            spot = _place(opts, directory, "emi-" + which)
            report.crates.append(spot.folder)
            write_crate(spot.folder, twisted, opts.rattle_root,
                        o3=opts.o3, proved=opts.proved,
                        spec_style=opts.spec_style,
                        standalone=not opts.shared_workspace,
                        disk_cache=opts.disk_cache)
            step = (harness.build_with_bazel(spot.root, prog.crate,
                                             found["bazel"],
                                             timeout=opts.build_timeout,
                                             package=spot.package)
                    if engine == "bazel"
                    else harness.build_with_rattle(spot.folder, found["rattle"],
                                                   timeout=opts.build_timeout))
            step.name = "emi:" + which
            report.steps.append(step)
            if step.outcome == OK:
                binary = _binary_path(spot.root, prog.crate, spot.package)
                runner = harness.runner_for(found, opts.run_binary)
                if runner is not None and binary:
                    # `expected` is the *original's* output, deliberately.
                    ran = harness.run_binary(binary, expected, runner)
                    ran.name = "emi:run-" + which
                    report.steps.append(ran)
    return report


def test_one(seed: int, opts: Options,
             found: Optional[Dict[str, Optional[str]]] = None) -> Report:
    prog = generate(seed, opts.config, swarm=opts.swarm)
    directory = os.path.join(opts.work, "seed-{:08d}".format(seed))
    shutil.rmtree(directory, ignore_errors=True)
    return judge(prog, directory, opts, found)


def run_probe(probe, opts: Options,
              found: Optional[Dict[str, Optional[str]]] = None) -> Report:
    """Builds one probe crate and judges it against what the probe expects."""
    found = found or harness.tools(opts.rattle_root)
    directory = os.path.join(opts.work, "probes")
    report = Report(seed=0, crate=probe.crate, directory=directory)
    if opts.shared_workspace:
        write_workspace(opts.workspace, opts.rattle_root, opts.disk_cache)
    spot = _place(opts, directory, probe.name)
    shutil.rmtree(spot.folder, ignore_errors=True)
    report.crates.append(spot.folder)

    if probe.files:
        from .crate import _write, bazelrc, module_bazel
        if not opts.shared_workspace:
            _write(os.path.join(spot.folder, "MODULE.bazel"),
                   module_bazel(opts.rattle_root))
            _write(os.path.join(spot.folder, ".bazelrc"), bazelrc(opts.disk_cache))
        _write(os.path.join(spot.folder, "BUILD.bazel"),
               'load("@rattle//bazel:rules.bzl", "rattle_binary")\n\n'
               'rattle_binary(\n    name = "{}",\n'
               '{}'
               '    deps = ["@rattle//library/std"],\n)\n'.format(
                   probe.crate,
                   "" if probe.proved else "    proved = False,\n"))
        for name, text in probe.files.items():
            _write(os.path.join(spot.folder, name), text)
        # `proofs` meant nothing on a `files` probe: it was read only on the
        # branch below, so a probe that asked for the default tactic silently
        # did not get it and then failed on the ordinary proof burden instead
        # of answering its own question. The field now means the same thing
        # whichever way the crate is written.
        if probe.proofs and "proofs/Lib.antt" not in probe.files:
            _write(os.path.join(spot.folder, "proofs", "Lib.antt"),
                   probe.proofs.format(crate=probe.crate))
        expected = None
    else:
        prog = probe.program
        prog.crate = probe.crate
        write_crate(spot.folder, prog, opts.rattle_root, extra_rt=probe.extra_rt,
                    proved=probe.proved, spec_style=probe.spec_style,
                    standalone=not opts.shared_workspace,
                    disk_cache=opts.disk_cache,
                    proofs_override=(probe.proofs.format(crate=probe.crate)
                                     if probe.proofs else None))
        expected = expected_stdout(prog)
        if found["rustc"] and not probe.extra_rt:
            # The twin confirms the probe is a sound program before we ask the
            # compiler whether it is a provable one.
            report.steps.extend(harness.twin(spot.folder, expected, found["rustc"]))

    engine = opts.chosen_engine(found)
    if engine == "none":
        report.steps.append(Step("rattle:build", SKIPPED, "no Rattle compiler"))
        return report

    # "either" asks only that the compiler not fall over, so it is built as a
    # normal program and judged by whether it crashed.
    expect = "accept" if probe.expects == "either" else probe.expects
    build = (harness.build_with_bazel(spot.root, probe.crate, found["bazel"],
                                      timeout=opts.build_timeout,
                                      expect=expect, package=spot.package)
             if engine == "bazel"
             else harness.build_with_rattle(spot.folder, found["rattle"],
                                            timeout=opts.build_timeout,
                                            expect=expect))
    if probe.expects == "either" and build.outcome in (harness.BUILD_FAIL,
                                                       harness.PROOF_OPEN):
        build.outcome = OK
        build.detail = "refused, which is one of the two fair answers"
    report.steps.append(build)

    if build.outcome == OK and probe.expects == "accept" and expected is not None:
        runner = harness.runner_for(found, opts.run_binary)
        binary = _binary_path(spot.root, probe.crate, spot.package)
        if runner is not None and binary:
            report.steps.append(harness.run_binary(binary, expected, runner))
    return report


def discard(report: Report) -> None:
    """Delete a passing seed's crate trees.

    A campaign writes a full crate per seed -- source, specs, proofs, the twin,
    the O3 copy and one per mutant -- and nothing ever removed them. Twenty
    thousand seeds of that filled a 1.8T disk to 100%, at which point the host
    stopped answering ssh and no campaign could run at all. Volume is the whole
    point of a campaign, so the artifacts of a seed that found nothing are
    deleted as soon as it has found nothing. A seed that *did* find something
    has already been copied into `findings/` by `record`, so nothing a finding
    needs is removed here.
    """
    for folder in list(report.crates) + [report.directory]:
        if not folder:
            continue
        shutil.rmtree(folder, ignore_errors=True)
        # A crate sits at `workspace-N/seed-X/base`; removing it leaves
        # `seed-X` behind as an empty shell. Thousands of those are still an
        # inode each, so the parent goes too once it is empty. `rmdir` rather
        # than `rmtree`: anything still in there belongs to someone else.
        parent = os.path.dirname(folder)
        if os.path.basename(parent).startswith("seed-"):
            try:
                os.rmdir(parent)
            except OSError:
                pass


def record(report: Report, findings: str, rattle_root: str = "",
           disk_cache: Optional[str] = None) -> Optional[str]:
    """Files an interesting report under its fingerprint; returns the folder."""
    if report.outcome in (OK, SKIPPED):
        return None
    folder = os.path.join(findings, report.fingerprint())
    if os.path.exists(folder):
        with open(os.path.join(folder, "seeds.txt"), "a") as handle:
            handle.write("{}\n".format(report.seed))
        return folder
    os.makedirs(folder, exist_ok=True)
    with open(os.path.join(folder, "report.json"), "w") as handle:
        json.dump(report.as_dict(), handle, indent=2)
    # The tail of the output goes in the report; the whole thing goes here,
    # because the first real rejection is the one we most want to read.
    logs = os.path.join(folder, "logs")
    for step in report.steps:
        if step.log:
            os.makedirs(logs, exist_ok=True)
            name = step.name.replace(":", "-").replace("/", "-")
            with open(os.path.join(logs, name + ".log"), "w") as handle:
                handle.write(step.command + "\n\n" if step.command else "")
                handle.write(step.log)
    if report.goals:
        with open(os.path.join(folder, "goals.txt"), "w") as handle:
            handle.write("\n".join(report.goals) + "\n")
    with open(os.path.join(folder, "seeds.txt"), "w") as handle:
        handle.write("{}\n".format(report.seed))
    for source in report.crates:
        if not os.path.isdir(source):
            continue
        target = os.path.join(folder, os.path.basename(source))
        shutil.copytree(source, target, dirs_exist_ok=True)
        # A campaign's crates are packages inside one shared module, so the
        # copy arrives without a MODULE.bazel and `bazel build` refuses it.
        # A filed finding should build where it lands.
        module = os.path.join(target, "MODULE.bazel")
        if not os.path.exists(module):
            from .crate import bazelrc, module_bazel
            with open(module, "w") as handle:
                handle.write(module_bazel(rattle_root))
            with open(os.path.join(target, ".bazelrc"), "w") as handle:
                handle.write(bazelrc(disk_cache))
    return folder
