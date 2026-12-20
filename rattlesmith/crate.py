"""Writing a generated program out as a Bazel module, plus its oracle."""

from __future__ import annotations

import json
import os
from typing import Optional

from . import antt, emit, wire
from .ir import Program, checksum, eval_fn, expected_stdout

# Each bazel invocation defaults to using every core, and a campaign runs
# several at once -- eight harness jobs on a 48-core host is eight JVMs each
# believing it owns all 48. That host stopped answering ssh three times during
# campaigns, with load averages past 1700 on the first occasion, and this is
# the most likely reason: not the disk, which was bounded separately, but
# wholesale CPU and memory oversubscription.
#
# Capped so that harness jobs times bazel jobs is about the core count. It is
# deliberately a cap and not a tuning: a campaign that finishes slowly beats a
# host that has to be power-cycled.
BAZELRC = ("try-import %workspace%/user.bazelrc\n"
           # Bounded by memory, because that is the binding constraint. The
           # compiler proves as it compiles and needs about 6 GB per
           # invocation -- measured at 5.5-6.1 GB resident, and
           # bootstrap/recheck/README.md wants 33 GB for a whole verified
           # build -- so a host with 93 GB holds about fifteen at once. It was
           # given sixteen, which is 90 GB, and it spent a quarter of its time
           # with every process stalled on memory and stopped answering ssh
           # while still alive.
           #
           # `--local_resources=memory` is what makes bazel schedule on this
           # rather than on cores: it will not start an action it has no
           # memory budget for, whatever the core count says.
           "build --jobs=4\n"
           "build --local_resources=cpu=4\n"
           "build --local_resources=memory=12288\n")


def bazelrc(disk_cache: Optional[str] = None) -> str:
    """Bazel options for a generated workspace.

    The disk cache is the difference between a campaign that finishes and one
    that rebuilds `library/std` once per seed.
    """
    lines = [BAZELRC.strip()]
    if disk_cache:
        lines.append("build --disk_cache={}".format(disk_cache))
        lines.append("build --repository_cache={}".format(
            os.path.join(os.path.dirname(disk_cache), "bazel-repo")))
        # Bazel's disk cache has no bound by default (`max_size` is 0), so it
        # grows for as long as campaigns run. It reached 107G while the
        # campaign's own artifacts were 137M -- the seed cleanup was working
        # and the cache was quietly eating the disk anyway, which is most of
        # how a 1.8T volume ended up at zero bytes free and the host stopped
        # answering. Bounded, it still does the job it is here for: keeping
        # `library/std` from being rebuilt once per seed.
        lines.append("build --experimental_disk_cache_gc_max_size=48G")
        lines.append("build --experimental_disk_cache_gc_max_age=12h")
    return "\n".join(lines) + "\n"


def module_bazel(rattle_root: str) -> str:
    return ('bazel_dep(name = "rattle")\n'
            'local_path_override(\n'
            '    module_name = "rattle",\n'
            '    path = "{}",\n'
            ')\n').format(rattle_root)


def build_bazel(prog: Program, o3: bool = False, proved: bool = True) -> str:
    lines = ['load("@rattle//bazel:rules.bzl", "rattle_binary")',
             "",
             "rattle_binary(",
             '    name = "{}",'.format(prog.crate),
             '    deps = ["@rattle//library/std"],']
    if prog.globals:
        # "A constant or a static that calls the library, such as
        # AtomicUsize::new(0) .. needs const_eval = True in its crate's rule."
        lines.append("    const_eval = True,")
    if o3:
        lines.append("    o3 = True,")
    if not proved:
        lines.append("    proved = False,")
    lines.append(")")
    return "\n".join(lines) + "\n"


def _write(path: str, text: str) -> None:
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w") as handle:
        handle.write(text)


def write_workspace(root: str, rattle_root: str,
                    disk_cache: Optional[str] = None) -> str:
    """The module every crate of a campaign is a package of.

    Each crate used to be its own Bazel module, which meant rebuilding
    `library/std` once per seed. One workspace with many packages shares the
    cache, and `bazel build //seed-00001:crate` is then seconds rather than
    hours.
    """
    _write(os.path.join(root, "MODULE.bazel"), module_bazel(rattle_root))
    _write(os.path.join(root, ".bazelrc"), bazelrc(disk_cache))
    _write(os.path.join(root, "BUILD.bazel"), "# packages live in subfolders\n")
    return root


def write_crate(out: str, code: Program, rattle_root: str,
                spec: Optional[Program] = None, o3: bool = False,
                proved: bool = True, spec_style: str = "inline",
                extra_rt: str = "", weak_invariants: bool = False,
                stall_measure: bool = False,
                standalone: bool = True,
                disk_cache: Optional[str] = None,
                proofs_override: Optional[str] = None) -> str:
    """Writes the crate. `spec` defaults to `code`; a different one is a mutant.

    `code` decides what runs and `spec` decides what is claimed, which is how
    the soundness mutants are built: the same program with a claim that is a
    little bit false.

    `standalone` writes a Bazel module of its own, which is what you want for a
    crate you will keep or send to someone. A campaign passes False and puts
    the crate in a shared workspace instead.

    `proofs_override` replaces `proofs/Lib.antt`, which is how the interrogation
    probes ask the compiler a question instead of making a claim.
    """
    spec = spec or code
    source = emit.source(code, "rattle")
    if extra_rt:
        source = source.replace("#[unconfined]\nfn main()", extra_rt + "\n#[unconfined]\nfn main()")
    if standalone:
        _write(os.path.join(out, "MODULE.bazel"), module_bazel(rattle_root))
        _write(os.path.join(out, ".bazelrc"), bazelrc(disk_cache))
    _write(os.path.join(out, "BUILD.bazel"), build_bazel(code, o3=o3, proved=proved))
    _write(os.path.join(out, "src", "main.rt"), source)
    _write(os.path.join(out, "specs", "Lib.antt"), antt.specs_file(spec, spec_style))
    _write(os.path.join(out, "proofs", "Lib.antt"),
           proofs_override if proofs_override is not None else antt.proofs_file(spec))
    invariants = antt.invariants_file(spec)
    if weak_invariants:
        invariants = _weaken(invariants)
    if stall_measure:
        invariants = _stall(invariants)
    if invariants:
        _write(os.path.join(out, "proofs", "Invariants.antt"), invariants)
    _write(os.path.join(out, "twin", "main.rs"), emit.source(code, "rust"))
    _write(os.path.join(out, "oracle.json"), json.dumps(oracle(code), indent=2) + "\n")
    os.makedirs(out, exist_ok=True)
    wire.dump(code, os.path.join(out, "program.json"))
    if spec is not code:
        wire.dump(spec, os.path.join(out, "program.spec.json"))
    return out


def _weaken(invariants: str) -> str:
    """Replaces every invariant with `⊤`, which cannot imply the contract.

    The measure is left alone: it is a `ℕ`, not a proposition, so `⊤` there is
    a type error rather than a weaker claim -- and a mutant that fails to
    typecheck tests nothing about the prover. The compiler said as much:
    "the two types are `ℕ` (expected) and `Type 0` (found)".
    """
    out = []
    for line in invariants.splitlines():
        if "λ now." in line and "-measure" not in line:
            head = line.split("λ now.")[0]
            out.append(head + "λ now. ⊤;")
        else:
            out.append(line)
    return "\n".join(out) + "\n"


def _stall(invariants: str) -> str:
    """Replaces each loop measure with `0`, which cannot decrease.

    Well-typed -- a measure is a ℕ -- so the build gets as far as the
    termination proof, which is the part under test. Contrast `_weaken`, whose
    first version put `⊤` here and only produced a type error.
    """
    out = []
    for line in invariants.splitlines():
        if "-measure" in line and "λ now." in line:
            out.append(line.split("λ now.")[0] + "λ now. 0;")
        else:
            out.append(line)
    return "\n".join(out) + "\n"


def oracle(prog: Program) -> dict:
    fns = {fn.name: fn for fn in prog.functions}
    # The shared state has to be carried here too, exactly as `checksum` does:
    # a call's value depends on what the calls before it left behind.
    glob = {name: 0 for name in prog.globals}
    calls = []
    for site in prog.calls:
        value = eval_fn(fns[site.fn], site.args, fns, glob)
        calls.append({"fn": site.fn, "args": site.args, "value": value})
    return {
        "seed": prog.seed,
        "crate": prog.crate,
        "tiers": list(prog.tiers),
        "checksum": "{:016x}".format(checksum(prog)),
        "stdout": expected_stdout(prog),
        "globals": glob,
        "calls": calls,
    }
