"""The command line.

    rsmith zoo   --seed 7                  print one program
    rsmith gen   --seed 7 --out /tmp/c     write the crate, its specs and its oracle
    rsmith run   --seed 7                  one program through every judge
    rsmith fuzz  --count 200 --jobs 8      a campaign, with findings filed by fingerprint
    rsmith reduce --seed 7                 shrink a failure to its smallest form
    rsmith selftest --count 300            check the generator against rustc
    rsmith table                           the operator table and how much we trust it
"""

from __future__ import annotations

import argparse
import json
import os
import subprocess
import queue
import random
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from typing import List, Optional

from . import antt, emit, harness, stats, wire
from .crate import write_crate
from .drive import Options, record, test_one, discard
from .gen import Config, generate
from .harness import OK, SKIPPED
from .floats import Indeterminate
from .ir import checksum, expected_stdout
from .reduce import shrink

def _find_rattle_root() -> str:
    """Where the Rattle repository's `rattle/` folder is, on this machine."""
    named = os.environ.get("RATTLE_ROOT")
    candidates = ([named] if named else []) + [
        os.path.expanduser("~/code/rattle/rattle"),
        os.path.expanduser("~/Documents/code/rattle/rattle"),
        os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
                     "..", "rattle", "rattle"),
    ]
    for candidate in candidates:
        if os.path.isdir(os.path.join(candidate, "bazel")):
            return os.path.abspath(candidate)
    return candidates[0]


DEFAULT_ROOT = _find_rattle_root()
DEFAULT_WORK = os.path.join(os.path.expanduser("~"), ".cache", "rattle-smith")


def _traced(error: Exception) -> str:
    """`repr` plus the innermost frame, which is what localises a crash.

    `ZeroDivisionError('integer division or modulo by zero')` on its own names
    neither the file nor the line, and the seed that produced it could not be
    made to reproduce outside the campaign.
    """
    import traceback
    frames = traceback.extract_tb(error.__traceback__)
    where = ""
    if frames:
        last = frames[-1]
        where = "\n  at {}:{} in {}\n  {}".format(
            os.path.basename(last.filename), last.lineno, last.name,
            (last.line or "").strip())
    return repr(error) + where


def config_from(args) -> Config:
    cfg = Config()
    if getattr(args, "wild", False):
        cfg = cfg.with_wild()
    if getattr(args, "no_branches", False):
        cfg.branches = False
    if getattr(args, "signed_bounds", False):
        cfg.signed_bounds = True
    if getattr(args, "no_contracts", False):
        cfg.contracts = False
    if getattr(args, "globals", None):
        cfg.globals_count = (1, args.globals)
    if getattr(args, "generic_chain", None):
        cfg.generic_chain = (2, args.generic_chain)
    if getattr(args, "big", False):
        # Size is what stresses a backend: many live values, deep expressions,
        # long functions, long inputs.
        cfg.functions = (6, 10)
        cfg.lets = (6, 16)
        cfg.params = (2, 4)
        cfg.depth = 5
        cfg.calls = (8, 20)
        cfg.slice_len = (0, 48)
        cfg.generic_chain = (4, 24)
        cfg.globals_count = (1, 3)
    if getattr(args, "stress", False):
        # Aimed at the one thing no theorem covers: that the compiler itself
        # terminates and does not fall over. `Result.antt` proves the produced
        # executable meets its claim; it says nothing about the compiler's own
        # resource use, so a hang, an abort or an out-of-memory is a finding
        # that no amount of verification rules out.
        #
        # `--big` stresses the backend with size. This goes after the front end
        # and the prover instead: types nested near the documented limit of
        # 128, long generic chains, deeply nested control flow, and a statement
        # budget large enough that proof search has real work to do.
        cfg.functions = (8, 14)
        cfg.lets = (10, 20)
        cfg.params = (3, 5)
        cfg.depth = 6
        cfg.calls = (10, 24)
        cfg.type_depth = 96            # the probe puts the hard refusal at 128
        cfg.generic_chain = (8, 40)
        cfg.stmt_depth = 8
        cfg.block_size = (3, 7)
        cfg.stmt_budget = 240
        cfg.globals_count = (2, 4)
    if getattr(args, "depth", None):
        cfg.depth = args.depth
    if getattr(args, "functions", None):
        cfg.functions = (args.functions, args.functions)
    if getattr(args, "schemas", None):
        cfg.schemas = tuple(args.schemas.split(","))
    # Three-valued: None leaves the default alone, True and False are the
    # explicit switches. These were once `store_true` against a default of
    # False, and when the defaults flipped to True the flags became no-ops
    # that still advertised "off until the probe runs" -- a flag that reports
    # nothing when it does nothing, which is the failure this project keeps
    # finding in its own tools.
    if getattr(args, "narrow_widths", None) is not None:
        cfg.narrow_widths = args.narrow_widths
    if getattr(args, "simd_lanes", None) is not None:
        cfg.simd_lanes = args.simd_lanes
    if getattr(args, "maybe_nan", None) is not None:
        cfg.maybe_nan = args.maybe_nan
    return cfg


def options_from(args) -> Options:
    return Options(
        o3_diff=getattr(args, "o3_diff", False),
        swarm=getattr(args, "swarm", False),
        emi=getattr(args, "emi", False),
        bare_proofs=getattr(args, "bare_proofs", False),
        shared_workspace=not getattr(args, "separate_modules", False),
        proved=not getattr(args, "unproved", False),
        rattle_root=os.path.abspath(args.rattle_root),
        work=os.path.abspath(args.work),
        config=config_from(args),
        engine=args.engine,
        mutate=args.mutate,
        o3=getattr(args, "o3", False),
        spec_style=getattr(args, "spec_style", "inline"),
        build_timeout=getattr(args, "timeout", 1800),
    )


# ---------------------------------------------------------------------------


def _program(args):
    """The program a command works on: from a file, or from the seed."""
    if getattr(args, "program", None):
        return wire.load(args.program)
    return generate(args.seed, config_from(args), swarm=getattr(args, "swarm", False))


def cmd_zoo(args) -> int:
    prog = _program(args)
    if args.dialect == "antt":
        print(antt.specs_file(prog))
        print("-- proofs/Invariants.antt " + "-" * 40)
        print(antt.invariants_file(prog) or "-- (no loops)")
        print("-- proofs/Lib.antt " + "-" * 46)
        print(antt.proofs_file(prog))
    else:
        print(emit.source(prog, args.dialect))
    if args.dialect != "antt":
        print("// expects: {}".format(expected_stdout(prog).strip()))
    return 0


def cmd_gen(args) -> int:
    prog = _program(args)
    out = args.out or os.path.join(DEFAULT_WORK, "gen", prog.crate)
    write_crate(out, prog, os.path.abspath(args.rattle_root), o3=args.o3,
                spec_style=args.spec_style)
    print("wrote {}".format(out))
    print("  crate     {}".format(prog.crate))
    print("  functions {}".format(", ".join(f.name for f in prog.functions)))
    print("  nodes     {}".format(prog.size()))
    print("  expects   {}".format(expected_stdout(prog).strip()))
    for note in prog.notes:
        print("  {}".format(note))
    print("  build     cd {} && bazel build //:{}".format(out, prog.crate))
    print("  replay    ./rsmith run --program {}/program.json".format(out))
    return 0


def _print_report(report, verbose: bool = False) -> None:
    mark = {OK: "ok ", SKIPPED: "-- "}.get(report.outcome, "!! ")
    print("{}seed {:<10} {:<16} {}".format(mark, report.seed, report.outcome,
                                           report.fingerprint()))
    for step in report.steps:
        if verbose or step.interesting:
            print("    {:<22} {}".format(step.name, step.outcome))
            if step.detail and (verbose or step.interesting):
                for line in step.detail.splitlines()[:12]:
                    print("      | {}".format(line))


def cmd_run(args) -> int:
    opts = options_from(args)
    found = harness.tools(opts.rattle_root)
    if getattr(args, "program", None):
        from .drive import judge
        prog = wire.load(args.program)
        folder = os.path.join(opts.work, "replay-{}".format(prog.crate))
        report = judge(prog, folder, opts, found)
    else:
        report = test_one(args.seed, opts, found)
    _print_report(report, verbose=True)
    if report.outcome not in (OK, SKIPPED):
        folder = record(report, os.path.join(opts.work, "findings"),
                        opts.rattle_root, opts.disk_cache)
        print("filed under {}".format(folder))
    return 0 if report.outcome in (OK, SKIPPED) else 1


def cmd_fuzz(args) -> int:
    opts = options_from(args)
    # `pkill -f "rsmith fuzz"` matches the shell that launched it as well, so
    # stopping a campaign that way kills the caller. The pid file is the
    # supported way: `kill $(cat ~/.cache/rattle-smith/campaign.pid)`.
    os.makedirs(opts.work, exist_ok=True)
    pid_file = os.path.join(opts.work, "campaign.pid")
    with open(pid_file, "w") as handle:
        handle.write("{}\n".format(os.getpid()))
    found = harness.tools(opts.rattle_root)
    engine = opts.chosen_engine(found)
    print("rattle-smith: engine={} rustc={} seeds {}..{}".format(
        engine, "yes" if found["rustc"] else "no",
        args.start, args.start + args.count - 1))
    if engine == "none":
        print("note: no Rattle compiler found, so only the generator and the "
              "Rust twin are being exercised (see --rattle-root)")

    findings = os.path.join(opts.work, "findings")
    os.makedirs(findings, exist_ok=True)
    seeds = list(range(args.start, args.start + args.count))
    tally = {}
    seen = {}
    started = time.time()

    covered = stats.Coverage()
    # One workspace per worker; see Options.slot.
    slots = queue.Queue()
    for slot in range(max(args.jobs, 1)):
        slots.put(slot)

    def one(seed: int):
        slot = slots.get()
        from .harness import GEN_BUG, Report, Step
        try:
            covered.add(generate(seed, opts.config, swarm=opts.swarm))
        except Exception as error:  # a generator bug is a finding too
            report = Report(seed=seed, crate="?", directory="")
            report.steps.append(Step("generator", GEN_BUG,
                                     _traced(error)))
            return report
        finally:
            slots.put(slot)
        slot = slots.get()
        try:
            return test_one(seed, opts.for_slot(slot), found)
        except Exception as error:
            # Not the generator. The two were caught together and both filed
            # as "generator", which sent an hour of this project looking for a
            # division in a generator that does not divide: the crash was
            # downstream and the label said otherwise. A finding that names the
            # wrong component is worse than one that names none.
            report = Report(seed=seed, crate="?", directory="")
            report.steps.append(Step("harness", GEN_BUG, _traced(error)))
            return report
        finally:
            slots.put(slot)

    def _free_bytes() -> int:
        stat = os.statvfs(opts.work)
        return stat.f_bavail * stat.f_frsize

    def _available_gib() -> Optional[float]:
        """Memory the kernel says is actually available, or None if unknown.

        `MemAvailable`, not `MemFree`: the latter looks alarming on any healthy
        machine with a page cache. Linux only; elsewhere the guard is skipped
        rather than guessed at.
        """
        try:
            with open("/proc/meminfo") as handle:
                for line in handle:
                    if line.startswith("MemAvailable:"):
                        return int(line.split()[1]) / (1024.0 * 1024.0)
        except OSError:
            return None
        return None

    def _compilers_running() -> int:
        try:
            return len(subprocess.run(["pgrep", "-x", "rattle"],
                                      capture_output=True, text=True
                                      ).stdout.split())
        except Exception:
            return 0

    # A campaign that runs out of disk does not stop; it keeps going and files
    # nonsense, because every build fails for a reason that has nothing to do
    # with the compiler. One filled a 1.8T disk to zero bytes free. So it is
    # checked up front and again as it goes, and the campaign stops rather than
    # reporting findings it cannot trust.
    floor = 20 * 1024 * 1024 * 1024          # 20 GiB
    if _free_bytes() < floor:
        print("only {:.1f} GiB free under {} -- a campaign needs more room "
              "than that, and will report build failures that mean nothing. "
              "Free some space first.".format(
                  _free_bytes() / (1024 ** 3), opts.work))
        return 2

    stopped_for_space = False
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for report in pool.map(one, seeds):
            tally[report.outcome] = tally.get(report.outcome, 0) + 1
            if report.outcome not in (OK, SKIPPED):
                fingerprint = report.fingerprint()
                fresh = fingerprint not in seen
                seen[fingerprint] = seen.get(fingerprint, 0) + 1
                folder = record(report, findings, opts.rattle_root,
                                opts.disk_cache)
                if fresh:
                    _print_report(report)
                    print("    filed {}".format(folder))
            else:
                if args.verbose:
                    _print_report(report)
                # Nothing was found here, and the crate tree is large. See
                # `drive.discard` -- without this a long campaign fills the
                # disk and then cannot run at all.
                if not getattr(args, "keep_all", False):
                    discard(report)
            if not stopped_for_space and _free_bytes() < floor:
                stopped_for_space = True
                print("\nout of disk: {:.1f} GiB free, stopping. Everything "
                      "reported up to here stands; nothing after it would "
                      "have.".format(_free_bytes() / (1024 ** 3)))
                break
            # Memory is what actually takes a host down. The compiler proves as
            # it compiles and holds about 6 GB per invocation, so a handful of
            # them exhausts a 93 GB machine; it then thrashes on swap and stops
            # answering ssh while still alive, and the campaign cheerfully
            # carries on filing build failures that mean nothing. A campaign
            # should notice that it is the cause.
            spare = _available_gib()
            if not stopped_for_space and spare is not None and spare < 6.0:
                stopped_for_space = True
                print("\nout of memory: {:.1f} GiB available with {} compilers "
                      "running, stopping before the host becomes unreachable. "
                      "Lower --jobs; about 6 GiB is needed per compiler."
                      .format(spare, _compilers_running()))
                break

    try:
        os.remove(pid_file)
    except OSError:
        pass
    print("\n{} seeds in {:.1f}s".format(len(seeds), time.time() - started))
    for outcome, count in sorted(tally.items(), key=lambda kv: -kv[1]):
        print("  {:<18} {}".format(outcome, count))
    if seen:
        print("\ndistinct findings:")
        for fingerprint, count in sorted(seen.items(), key=lambda kv: -kv[1]):
            print("  {:<28} x{}".format(fingerprint, count))
        print("\n`rsmith goals` lists the open goals these ran into")
    # A clean run only means something next to what was in it.
    missing = [name for name in covered.unused
               if __import__("rattlesmith.ops", fromlist=["OPS"]).OPS[name].tier
               in opts.config.tiers]
    print("\ncovered: {} of {} operators, schemas {}".format(
        len(covered.ops), len(covered.ops) + len(missing),
        "+".join("{} {}".format(v, k) for k, v in covered.schemas.most_common())))
    if missing:
        print("not generated, so not tested: {}".format(", ".join(missing)))
    if args.verbose:
        print()
        print(covered.report(opts.config.tiers))
    return 1 if seen else 0


def cmd_selftest(args) -> int:
    """Checks the generator itself: the oracle against rustc, on many seeds.

    This is the part that runs without a Rattle compiler, and it is what keeps
    a future finding honest -- if the oracle and rustc ever disagree, the bug
    is ours until proven otherwise.
    """
    rustc = harness.tools(os.path.abspath(args.rattle_root))["rustc"]
    if not rustc:
        print("no rustc on PATH, nothing to compare against")
        return 2
    work = os.path.join(os.path.abspath(args.work), "selftest")
    os.makedirs(work, exist_ok=True)
    cfg = config_from(args)
    root = os.path.abspath(args.rattle_root)
    swarm = getattr(args, "swarm", False)

    def one(seed: int):
        prog = generate(seed, cfg, swarm=swarm)
        folder = os.path.join(work, "s{}".format(seed))
        try:
            expected = expected_stdout(prog)
        except Indeterminate:
            # Not a disagreement: the standard does not fix this program's
            # answer, so there is nothing for the twin to be right or wrong
            # about. See `floats.Indeterminate`.
            return seed, prog, []
        write_crate(folder, prog, root)
        steps = harness.twin(folder, expected, rustc, timeout=180)
        return seed, prog, [s for s in steps if s.interesting]

    bad = 0
    done = 0
    started = time.time()
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for seed, prog, worst in pool.map(
                one, range(args.start, args.start + args.count)):
            done += 1
            if worst:
                bad += 1
                print("!! seed {} {}".format(seed, worst[0].outcome))
                for line in worst[0].detail.splitlines()[:10]:
                    print("   | {}".format(line))
            elif args.verbose:
                print("ok seed {} {}".format(seed, expected_stdout(prog).strip()))
            if done % 50 == 0:
                print("   .. {}/{} seeds, {} disagreements, {:.0f}s".format(
                    done, args.count, bad, time.time() - started))
    print("{} seeds in {:.0f}s, {} disagreements between the oracle and rustc".format(
        args.count, time.time() - started, bad))
    return 1 if bad else 0


def cmd_reduce(args) -> int:
    opts = options_from(args)
    found = harness.tools(opts.rattle_root)
    # `swarm=opts.swarm`, which was missing. `test_one` below *does* pass it,
    # so the reducer verified that one program reproduced and then shrank a
    # different one: for a swarm seed the two are not the same program at all.
    # Every probe on the wrong program then failed, nothing could be removed,
    # and the run reported "32 -> 32 nodes" and printed an unrelated program
    # as the reduction. Every campaign this project has run used --swarm, so
    # the reducer has never once worked.
    prog = generate(args.seed, opts.config, swarm=opts.swarm)
    first = test_one(args.seed, opts, found)
    if first.outcome in (OK, SKIPPED):
        print("seed {} is not interesting ({}), nothing to reduce".format(
            args.seed, first.outcome))
        return 0
    target = first.fingerprint() if args.exact else first.outcome
    print("reducing seed {}: keeping {}".format(args.seed, target))

    # And check the premise before spending a thousand builds on it: the
    # program about to be shrunk has to reproduce, not merely some program
    # grown from the same seed.
    from .drive import judge as _judge
    check = _judge(prog, os.path.join(opts.work, "reduce-check"), opts, found)
    reproduces = (check.fingerprint() if args.exact else check.outcome) == target
    if not reproduces:
        print("the program regenerated here does not reproduce {} (it gives "
              "{}), so there is nothing to shrink. The configuration must "
              "match the campaign's exactly -- --schemas and --swarm "
              "included.".format(target, check.outcome))
        return 2

    work = os.path.join(opts.work, "reduce-{}".format(args.seed))
    counter = {"n": 0}

    def probe(candidate) -> bool:
        counter["n"] += 1
        folder = os.path.join(work, "try{:04d}".format(counter["n"]))
        from .drive import judge
        report = judge(candidate, folder, opts, found)
        return (report.fingerprint() if args.exact else report.outcome) == target

    small = shrink(prog, probe, rounds=args.rounds, log=print)
    out = os.path.join(work, "reduced")
    write_crate(out, small, opts.rattle_root, spec_style=opts.spec_style)
    print("\n{} probes, {} -> {} nodes".format(counter["n"], prog.size(), small.size()))
    print("reduced crate at {}".format(out))
    print(emit.source(small, "rattle"))
    return 1


def cmd_doctor(args) -> int:
    """What this machine can and cannot judge."""
    root = os.path.abspath(args.rattle_root)
    found = harness.tools(root)
    print("rattle root  {}{}".format(root, "" if os.path.isdir(root) else "   (not found)"))
    for name, what in (("rustc", "the Rust twin, and with it the check on our own oracle"),
                       ("bazel", "building and proving the generated crate"),
                       ("rattle", "the bootstrapped compiler at rattle/build/rattle, "
                                  "which Bazel's own rules also run"),
                       ("qemu", "running the x86-64 Linux executable on this host")):
        mark = "yes" if found[name] else "no "
        print("  {:<8} {:<4} {}".format(name, mark, found[name] or "-> " + what))
    print("\nhost runs x86-64 Linux binaries: {}".format(
        "yes" if harness.host_runs_x86_linux() else "no"))
    engine = Options(rattle_root=root, work=args.work).chosen_engine(found)
    print("engine that would be used: {}".format(engine))
    if engine == "none":
        if found["bazel"] and not found["rattle"]:
            print("\nbazel is here but build/rattle is not, and the rules run "
                  "that file (//bazel:rattle -> //:bootstrapped), so nothing "
                  "can be built yet: finish ./bootstrap.sh first")
        print("\nonly the generator and the twin can be exercised; "
              "`selftest` is the useful command here")
    return 0


def cmd_negcontrol(args) -> int:
    """Proves the pipeline can fail, against the real compiler.

    Every campaign reports "all OK", and that claim is only worth something if
    a wrong answer would actually have been caught. This generates a program,
    builds and runs it for real, checks it matches the oracle, then corrupts
    one operator in the checksum fold, rebuilds, and requires the harness to
    report RUN_MISMATCH. If the second half passes silently, every clean
    campaign before it meant nothing.
    """
    from .drive import judge
    opts = options_from(args)
    opts.proved = False
    opts.run_binary = "always"
    found = harness.tools(opts.rattle_root)
    if opts.chosen_engine(found) == "none":
        print("no compiler to check against")
        return 2
    prog = generate(args.seed, config_from(args))
    directory = os.path.join(opts.work, "negcontrol-{}".format(args.seed))

    print("1. the program as generated")
    honest = judge(prog, directory, opts, found)
    ran = [s for s in honest.steps if s.name == "rattle:run"]
    if not ran or ran[0].outcome != OK:
        print("   could not even get a clean run: {}".format(honest.outcome))
        for step in honest.steps:
            print("   {:<20} {}".format(step.name, step.outcome))
        return 1
    print("   built, ran, matched the oracle")

    print("2. the same program with one operator changed")
    crate_dir = honest.crates[0]
    source = os.path.join(crate_dir, "src", "main.rt")
    with open(source) as handle:
        text = handle.read()
    # The corruption has to be one that this program can actually show. Turning
    # `h ^ v` into `h + v` changes nothing when every folded value is zero, or
    # when none of them share a bit with the accumulator -- and on seed 42 that
    # was exactly so, which made the harness report OK and the control call it
    # a failure when the harness had been right. So the oracle is asked first,
    # and corruptions are tried until one of them moves the answer.
    from .ir import mix as _mix, MASK64, FNV_PRIME
    import rattlesmith.ir as _ir

    def _corrupted_checksum(swap) -> int:
        original = _ir.mix
        _ir.mix = swap
        try:
            return _ir.checksum(prog)
        finally:
            _ir.mix = original

    attempts = [
        ("(h ^ v).wrapping_mul", "(h.wrapping_add(v)).wrapping_mul",
         lambda h, v: ((h + (v & MASK64)) * FNV_PRIME) & MASK64),
        ("(h ^ v).wrapping_mul", "(h ^ v).wrapping_add",
         lambda h, v: ((h ^ (v & MASK64)) + FNV_PRIME) & MASK64),
        ("(h ^ v).wrapping_mul", "(h ^ v.wrapping_add(1)).wrapping_mul",
         lambda h, v: ((h ^ ((v + 1) & MASK64)) * FNV_PRIME) & MASK64),
    ]
    honest_sum = _ir.checksum(prog)
    broken = text
    for needle, replacement, swap in attempts:
        if needle not in text:
            continue
        if _corrupted_checksum(swap) == honest_sum:
            print("   (skipping a corruption this program cannot show)")
            continue
        broken = text.replace(needle, replacement, 1)
        break
    if broken == text:
        print("   no corruption of the fold changes this program's answer; "
              "it cannot serve as a control")
        return 2
    with open(source, "w") as handle:
        handle.write(broken)

    from .drive import _binary_path, _place
    spot = _place(opts, directory, "base")
    step = (harness.build_with_bazel(spot.root, prog.crate, found["bazel"],
                                     timeout=opts.build_timeout,
                                     package=spot.package)
            if opts.chosen_engine(found) == "bazel"
            else harness.build_with_rattle(spot.folder, found["rattle"],
                                           timeout=opts.build_timeout))
    if step.outcome != OK:
        print("   the corrupted program did not build: {}".format(step.outcome))
        return 1
    binary = _binary_path(spot.root, prog.crate, spot.package)
    verdict = harness.run_binary(binary, expected_stdout(prog),
                                 harness.runner_for(found, "always"))
    print("   {}".format(verdict.detail or verdict.outcome))
    if verdict.outcome != harness.RUN_MISMATCH:
        print("\nFAILED: a wrong answer was not reported ({}). Every clean "
              "campaign is suspect until this passes.".format(verdict.outcome))
        return 1
    print("\nthe pipeline reports a wrong answer as {}, so a clean campaign "
          "means something".format(harness.RUN_MISMATCH))
    return 0


def cmd_restyle(args) -> int:
    """The same generated program, spelled differently, must be treated alike.

    Every rendering has to compile and print the same checksum. A refusal is a
    parser bug, since the plain rendering was accepted and nothing of substance
    changed; a different checksum is a miscompilation, since the two programs
    denote the same thing. See `restyle.py`.
    """
    from . import restyle as rs
    from .crate import _write, write_crate, write_workspace
    opts = options_from(args)
    found = harness.tools(opts.rattle_root)
    if opts.chosen_engine(found) == "none":
        print("no compiler to ask")
        return 2
    cfg = config_from(args)
    root = os.path.join(opts.work, "restyle")
    os.makedirs(root, exist_ok=True)
    write_workspace(root, opts.rattle_root, opts.disk_cache)

    refusals, mismatches, built = [], [], 0
    inert: Dict[str, int] = {}
    unbuildable = 0
    for seed in range(args.start, args.start + args.count):
        prog = generate(seed, cfg, swarm=getattr(args, "swarm", False))
        try:
            want = expected_stdout(prog)
        except Indeterminate:
            continue
        verdicts = {}
        plain_source = emit.source(prog, "rattle")
        for style in rs.STYLES:
            name = "s{}-{}".format(seed, style)
            if rs.needs_emitter(style):
                with emit.restyled(style):
                    source = emit.source(prog, "rattle")
            else:
                source = rs.restyle(emit.source(prog, "rattle"), style)
            # A style that renders the same file as `plain` compares a program
            # with itself and reports agreement. `parens` did exactly that --
            # declared in `STYLES` before it was implemented -- and `hex` did
            # too, because `main`'s call arguments were formatted directly
            # rather than through `render`, and on a typical seed that is where
            # every literal in the file is. So a style that changed nothing is
            # counted, not quietly passed.
            if style != "plain" and source == plain_source:
                inert.setdefault(style, 0)
                inert[style] += 1
                continue
            folder = os.path.join(root, name)
            crate = "rsmith_rs_{}_{}".format(seed, style)
            # The whole crate, specs and all, and only then the source
            # replaced. Stub spec files were written here at first, while the
            # emitted source still says `ensures { result ≡ specs.NAME_spec }`
            # -- so every rendering was refused, every verdict agreed, and the
            # run reported that as success. Zero binaries were produced across
            # 240 renderings and nothing said so.
            prog.crate = crate
            write_crate(folder, prog, opts.rattle_root, proved=False,
                        standalone=False, disk_cache=opts.disk_cache)
            _write(os.path.join(folder, "src", "main.rt"), source)
            step = harness.build_with_bazel(root, crate, found["bazel"],
                                            timeout=opts.build_timeout,
                                            package=name)
            built += 1
            verdicts[style] = step.outcome
            if step.outcome != OK:
                continue
            binary = os.path.join(root, "bazel-bin", name, crate)
            ran = harness.run_binary(binary, want,
                                     harness.runner_for(found, "auto"))
            if ran.outcome == harness.RUN_MISMATCH:
                mismatches.append((seed, style, ran.detail))
        accepted = [s for s, v in verdicts.items() if v == OK]
        # The premise of the whole check is that the plain rendering compiles.
        # If it does not, "every rendering was refused" is agreement and the
        # run reports success having proved nothing at all.
        if verdicts.get("plain") != OK:
            unbuildable += 1
            if unbuildable <= 3:
                print("\nseed {}: the plain rendering was refused, so nothing "
                      "could be compared. {}".format(
                          seed, verdicts.get("plain")))
            continue
        if accepted and len(accepted) != len(verdicts):
            refusals.append((seed, verdicts))
            print("\nseed {}: the same program was accepted in {} and refused "
                  "in {}".format(seed, accepted,
                                 [s for s in verdicts if s not in accepted]))

    print("\n{} renderings built over {} seeds".format(built, args.count))
    for style, count in sorted(inert.items()):
        print("{}: identical to plain on {} seeds, so it tested nothing there"
              .format(style, count))
    if mismatches:
        print("{} printed a different answer:".format(len(mismatches)))
        for seed, style, why in mismatches:
            print("  seed {} as {}: {}".format(seed, style, why))
    if unbuildable:
        print("{} seeds could not be compared at all, because the plain "
              "rendering itself was refused".format(unbuildable))
    compared = args.count - unbuildable
    if not refusals and not mismatches:
        if compared <= 0:
            print("nothing was compared: every plain rendering was refused, so "
                  "this run proved nothing")
            return 2
        print("every spelling was treated alike, over {} seeds that compiled"
              .format(compared))
    return 1 if (refusals or mismatches) else 0


def cmd_localise(args) -> int:
    """Which binding went wrong, rather than which program. See `localise.py`."""
    from . import localise as loc
    from .crate import _write, write_crate, write_workspace
    opts = options_from(args)
    found = harness.tools(opts.rattle_root)
    if opts.chosen_engine(found) == "none":
        print("no compiler to ask")
        return 2
    cfg = config_from(args)
    prog = generate(args.seed, cfg, swarm=getattr(args, "swarm", False))
    root = os.path.join(opts.work, "localise")
    os.makedirs(root, exist_ok=True)
    write_workspace(root, opts.rattle_root, opts.disk_cache)

    printable = sum(len(loc.bindings_of(fn)) for fn in prog.functions)
    print("seed {}: {} functions, {} printable bindings".format(
        args.seed, len(prog.functions), printable))
    if not printable:
        print("nothing to print: this program has no narrow, wide or bits "
              "bindings, which are the only ones that print as one integer")
        return 2

    verdicts = {}
    for label, o3 in (("default", False), ("o3", True)):
        name = "loc{}-{}".format(args.seed, label)
        folder = os.path.join(root, name)
        crate = "rsmith_loc_{}_{}".format(args.seed, label)
        prog.crate = crate
        write_crate(folder, prog, opts.rattle_root, proved=False, o3=o3,
                    standalone=False, disk_cache=opts.disk_cache)
        _write(os.path.join(folder, "src", "main.rt"),
               loc.instrumented(prog, "rattle"))
        step = harness.build_with_bazel(root, crate, found["bazel"],
                                        timeout=opts.build_timeout,
                                        package=name)
        if step.outcome != OK:
            print("{}: did not build -- {}".format(label, step.outcome))
            return 2
        binary = os.path.join(root, "bazel-bin", name, crate)
        import subprocess
        got = subprocess.run([binary], capture_output=True, text=True).stdout
        verdicts[label] = got.splitlines()
        problems = loc.compare(verdicts[label], prog)
        for why in problems:
            print("  {}: {}".format(label, why))

    # And where the two levels first part company, which is the thing to reduce.
    left, right = verdicts.get("default", []), verdicts.get("o3", [])
    for a, b in zip(left, right):
        if a != b and a.startswith("BIND"):
            print("\nfirst binding where the two levels differ:")
            print("  default: {}".format(a))
            print("  o3     : {}".format(b))
            break
    else:
        print("\nthe two levels agree on every printed binding")
    return 0


def cmd_syntax(args) -> int:
    """Programs that differ only where it should not matter, and must agree.

    Every bug reported in Rattle so far is the parser refusing valid code, and
    the rest of this project cannot see that class: it generates a tiny
    syntactic subset, and it records a refusal as its own `BUILD_FAIL`. See
    `syntax.py`.
    """
    import tempfile
    from . import syntax as syn
    from .crate import _write, write_workspace

    opts = options_from(args)
    found = harness.tools(opts.rattle_root)
    if opts.chosen_engine(found) == "none":
        print("no compiler to ask")
        return 2
    root = os.path.join(opts.work, "syntax")
    os.makedirs(root, exist_ok=True)
    write_workspace(root, opts.rattle_root, opts.disk_cache)

    def build(name, source):
        crate = "rsmith_syn_" + name.replace("-", "_")
        folder = os.path.join(root, name)
        _write(os.path.join(folder, "src", "main.rt"), source)
        _write(os.path.join(folder, "specs", "Lib.antt"),
               "-- a syntax probe states nothing\n")
        _write(os.path.join(folder, "proofs", "Lib.antt"),
               "-- a syntax probe states nothing\n")
        _write(os.path.join(folder, "BUILD.bazel"),
               'load("@rattle//bazel:rules.bzl", "rattle_binary")\n\n'
               'rattle_binary(\n    name = "{}",\n'
               '    deps = ["@rattle//library/std"],\n'
               '    proved = False,\n)\n'.format(crate))
        step = harness.build_with_bazel(root, crate, found["bazel"],
                                        timeout=opts.build_timeout,
                                        package=name)
        if step.outcome == OK:
            return True, ""
        first = ""
        for line in step.detail.splitlines():
            if line.startswith("error") or ".rt:" in line:
                first = line.strip()
                break
        return False, first or step.outcome

    chosen = [c for c in syn.cases()
              if not getattr(args, "only", None) or args.only in c.name]
    splits, vacuous, compiled = syn.probe_cases(build, chosen)

    print("{} programs compiled, over {} cases".format(compiled, len(chosen)))
    for item in vacuous:
        print()
        print(item.describe())
    for split in splits:
        print()
        print(split.describe())
    if not splits:
        print("\nno case split: every variation was treated alike")
    known = [s for s in splits if s.case.known_bug]
    if known:
        print("\n{} of the splits are bugs already reported, which is the "
              "control: a prober that cannot rediscover those is not yet "
              "evidence of anything.".format(len(known)))
    return 1 if splits else 0


def cmd_probe(args) -> int:
    """Runs the assumption probes and prints a verdict per assumption."""
    from .drive import run_probe
    from .probe import probes
    opts = options_from(args)
    found = harness.tools(opts.rattle_root)
    engine = opts.chosen_engine(found)
    chosen = [p for p in probes() if not args.only or p.name in args.only.split(",")]
    print("rattle-smith probe: {} assumptions, engine={}\n".format(len(chosen), engine))

    verdicts = []
    asked = []
    for probe in chosen:
        report = run_probe(probe, opts, found)
        build = [s for s in report.steps if s.name.startswith("rattle:build")]
        step = build[0] if build else None
        outcome = step.outcome if step else report.outcome
        held = outcome == OK
        if probe.harvest:
            # These are meant to be rejected; the answer is in the text.
            mark = "ASKED " if outcome in (OK, harness.BUILD_FAIL) else "------"
        else:
            mark = "HOLDS " if held else ("------" if outcome == SKIPPED else "BROKEN")
        print("{} {:<16} [{}] {}".format(mark, probe.name, probe.section,
                                         probe.question))
        if probe.harvest and step is not None and step.log:
            where = os.path.join(opts.work, "probes-log", probe.name + ".log")
            os.makedirs(os.path.dirname(where), exist_ok=True)
            with open(where, "w") as handle:
                handle.write(step.log)
            print("       read: {}".format(probe.harvest))
            print("       log:  {}".format(where))
            for line in step.log.splitlines()[:14]:
                print("        | {}".format(line))
            if report.goals:
                print("       names: {}".format(", ".join(report.goals[:10])))
            asked.append(probe.name)
        elif not held and outcome != SKIPPED:
            print("       -> {}".format(outcome))
            for line in (step.detail if step else "").splitlines()[:8]:
                print("        | {}".format(line))
            print("       means: {}".format(probe.means))
            if report.goals:
                print("       goals: {}".format(", ".join(report.goals[:6])))
        verdicts.append((probe, outcome, report))

    broken = [v for v in verdicts
              if v[1] not in (OK, SKIPPED) and not v[0].harvest]
    print("\n{} held, {} broken, {} asked, {} skipped".format(
        sum(1 for v in verdicts if v[1] == OK and not v[0].harvest),
        len(broken), len(asked),
        sum(1 for v in verdicts if v[1] == SKIPPED)))
    if broken:
        print("\nsections of calibration.md to revisit: {}".format(
            ", ".join(sorted({v[0].section for v in broken}))))
    if engine == "none":
        print("\nnothing was built: point --rattle-root at a repository with "
              "build/rattle, or install bazel")
    return 1 if broken else 0


def cmd_goals(args) -> int:
    """Aggregates the open goals a campaign ran into.

    A campaign's output is otherwise a pile of logs. What you actually want to
    know is which goals keep coming back, because that is the list of things
    either the prover or our proof skeleton cannot do yet -- and each entry
    turns into a line in calibration.md.
    """
    findings = args.findings or os.path.join(os.path.abspath(args.work), "findings")
    if not os.path.isdir(findings):
        print("no findings at {}".format(findings))
        return 0
    counts = {}
    outcomes = {}
    seeds = {}
    for entry in sorted(os.listdir(findings)):
        report = os.path.join(findings, entry, "report.json")
        if not os.path.exists(report):
            continue
        with open(report) as handle:
            data = json.load(handle)
        outcomes[data["outcome"]] = outcomes.get(data["outcome"], 0) + 1
        seen = os.path.join(findings, entry, "seeds.txt")
        count = sum(1 for _ in open(seen)) if os.path.exists(seen) else 1
        seeds[entry] = count
        for goal in data.get("goals", ()):
            counts[goal] = counts.get(goal, 0) + count
    print("{} distinct findings in {}".format(len(seeds), findings))
    for outcome, count in sorted(outcomes.items(), key=lambda kv: -kv[1]):
        print("  {:<18} {}".format(outcome, count))
    if counts:
        print("\nopen goals, by how many seeds hit them:")
        for goal, count in sorted(counts.items(), key=lambda kv: -kv[1]):
            print("  {:<44} {}".format(goal, count))
    else:
        print("\nno goal names were parsed out of these findings")
    return 0


def cmd_stats(args) -> int:
    """What a batch of seeds would contain, without building anything."""
    cfg = config_from(args)
    programs = (generate(seed, cfg, swarm=args.swarm)
                for seed in range(args.start, args.start + args.count))
    print(stats.over(programs).report(cfg.tiers))
    return 0


def cmd_table(args) -> int:
    from .ops import OPS
    order = {"pinned": 0, "documented": 1, "guessed": 2}
    print("{:<16} {:<11} {:<30} {}".format("operator", "tier", "in a contract", "source"))
    print("-" * 110)
    for op in sorted(OPS.values(), key=lambda o: (order[o.tier], o.name)):
        names = ["a", "b", "c"][: len(op.params)]
        print("{:<16} {:<11} {:<30} {}".format(
            op.name, op.tier, op.antt(*names), op.cite or op.note or ""))
    counts = {}
    for op in OPS.values():
        counts[op.tier] = counts.get(op.tier, 0) + 1
    print("\npinned     ({}) the AnTT column is copied from Rattle's own library "
          "contracts".format(counts.get("pinned", 0)))
    print("documented ({}) from docs/GUIDE.md or skills/rattle/SKILL.md".format(
        counts.get("documented", 0)))
    print("guessed    ({}) unconfirmed; only generated under --wild".format(
        counts.get("guessed", 0)))
    if not counts.get("guessed"):
        print("\nnothing is merely guessed at the moment, which is not the same "
              "as confirmed: see calibration.md")
    return 0


# ---------------------------------------------------------------------------


def parser() -> argparse.ArgumentParser:
    root = argparse.ArgumentParser(prog="rsmith", description=__doc__,
                                   formatter_class=argparse.RawDescriptionHelpFormatter)
    subs = root.add_subparsers(dest="command", required=True)

    def shared(sub, seed_default: Optional[int] = 0):
        sub.add_argument("--rattle-root", default=DEFAULT_ROOT,
                         help="the rattle/ folder of the Rattle repository")
        sub.add_argument("--work", default=DEFAULT_WORK)
        sub.add_argument("--wild", action="store_true",
                         help="also generate operators whose spec we only guessed")
        sub.add_argument("--no-branches", action="store_true")
        sub.add_argument("--signed-bounds", action="store_true",
                         help="two-sided `requires` on i32 (now the default; "
                              "confirmed by the signed_bound probe)")
        sub.add_argument("--depth", type=int)
        sub.add_argument("--functions", type=int)
        sub.add_argument("--schemas", help="pure,fold,filter")
        sub.add_argument("--spec-style", choices=("inline", "let"), default="inline")
        sub.add_argument("--engine", choices=("auto", "bazel", "rattle", "none"),
                         default="auto")
        sub.add_argument("--mutate", type=int, default=2,
                         help="soundness mutants per program (0 to switch off)")
        sub.add_argument("--swarm", action="store_true",
                         help="let each seed pick its own subset of features")
        sub.add_argument("--o3-diff", action="store_true",
                         help="also build at O3 and require the same output")
        sub.add_argument("--globals", type=int, metavar="N",
                         help="declare up to N shared AtomicU32 statics that "
                              "functions read and write")
        sub.add_argument("--generic-chain", type=int, metavar="N",
                         help="nest one generic wrapper up to N deep "
                              "(Hold<Hold<..<u32>>>)")
        sub.add_argument("--stress", action="store_true",
                         help="push the compiler rather than the program: deep "
                              "types, long generic chains, deeply nested "
                              "control flow. A hang or an abort here is a "
                              "finding no theorem excludes")
        sub.add_argument("--big", action="store_true",
                         help="large programs: more functions, more locals, "
                              "deeper expressions, longer inputs")
        sub.add_argument("--no-contracts", action="store_true",
                         help="write no contracts at all, which unlocks the "
                              "operators that have no AnTT spelling")
        sub.add_argument("--keep-all", action="store_true",
                         help="keep the crate tree of every seed, not only of "
                              "the ones that found something (fills a disk "
                              "fast; for debugging a single campaign)")
        sub.add_argument("--simd-lanes", action="store_true",
                         dest="simd_lanes", default=None,
                         help="generate Simd<u32, N> vector arithmetic. The "
                              "twin computes the same thing scalar, lane by "
                              "lane, so agreement is a statement about the "
                              "vectorisation. On by default since the simd_u32 "
                              "probe confirmed the API")
        sub.add_argument("--no-simd-lanes", action="store_false",
                         dest="simd_lanes",
                         help="suppress Simd entirely, including the schema")
        sub.add_argument("--narrow-widths", action="store_true",
                         dest="narrow_widths", default=None,
                         help="generate u8/u16 arithmetic. On by default since "
                              "the narrow_u8 and narrow_u16 probes confirmed "
                              "the scalar method names")
        sub.add_argument("--no-narrow-widths", action="store_false",
                         dest="narrow_widths",
                         help="suppress u8/u16 arithmetic. Worth doing once a "
                              "narrow-width defect is known: it is so easy to "
                              "hit that it crowds every other class out of a "
                              "campaign's findings")
        sub.add_argument("--maybe-nan", type=float, default=None,
                         dest="maybe_nan",
                         help="share of float functions that are MaybeNan<f64> "
                              "rather than f64 (0..1); a crate with contracts "
                              "always uses MaybeNan, since f64 leaves a goal")
        sub.add_argument("--unproved", action="store_true",
                         help="skip the proofs: hunt crashes and miscompiles, "
                              "which is much faster and needs nothing provable")
        sub.add_argument("--emi", action="store_true",
                         help="also build an equivalence-modulo-inputs mutant "
                              "of each program: code added to a branch the "
                              "inputs never enter, whose output must be "
                              "identical. The original program is the oracle, "
                              "so a difference is a compiler fault by "
                              "construction")
        sub.add_argument("--bare-proofs", action="store_true", dest="bare_proofs",
                         help="write no proof tactic, so every obligation is "
                              "reported as an open goal -- for measuring which "
                              "proof goals a corpus exercises (use with `goals`)")
        sub.add_argument("--timeout", type=int, default=1800)
        sub.add_argument("--separate-modules", action="store_true",
                         help="a Bazel module per crate; slow, but isolated")
        sub.add_argument("--o3", action="store_true")
        sub.add_argument("-v", "--verbose", action="store_true")

    zoo = subs.add_parser("zoo", help="print a program")
    zoo.add_argument("--seed", type=int, default=0)
    zoo.add_argument("--dialect", choices=("rattle", "rust", "antt"), default="rattle")
    zoo.add_argument("--program", help="read a program.json instead of a seed")
    shared(zoo)
    zoo.set_defaults(run=cmd_zoo)

    gen = subs.add_parser("gen", help="write a crate")
    gen.add_argument("--seed", type=int, default=0)
    gen.add_argument("--out")
    gen.add_argument("--program", help="read a program.json instead of a seed")
    shared(gen)
    gen.set_defaults(run=cmd_gen)

    run_one = subs.add_parser("run", help="one seed through every judge")
    run_one.add_argument("--seed", type=int, default=0)
    run_one.add_argument("--program", help="replay a program.json")
    shared(run_one)
    run_one.set_defaults(run=cmd_run)

    fuzz = subs.add_parser("fuzz", help="a campaign")
    fuzz.add_argument("--count", type=int, default=50)
    fuzz.add_argument("--start", type=int, default=0)
    fuzz.add_argument("--jobs", type=int, default=4)
    shared(fuzz)
    fuzz.set_defaults(run=cmd_fuzz)

    self_test = subs.add_parser("selftest", help="oracle against rustc")
    self_test.add_argument("--count", type=int, default=100)
    self_test.add_argument("--start", type=int, default=0)
    self_test.add_argument("--jobs", type=int, default=4)
    shared(self_test)
    self_test.set_defaults(run=cmd_selftest)

    red = subs.add_parser("reduce", help="shrink a failing seed")
    red.add_argument("--seed", type=int, required=True)
    red.add_argument("--rounds", type=int, default=8)
    red.add_argument("--exact", action="store_true",
                     help="keep the same fingerprint, not just the same outcome")
    shared(red)
    red.set_defaults(run=cmd_reduce)

    stats_cmd = subs.add_parser("stats", help="what a batch of seeds contains")
    stats_cmd.add_argument("--count", type=int, default=200)
    stats_cmd.add_argument("--start", type=int, default=0)
    shared(stats_cmd)
    stats_cmd.set_defaults(run=cmd_stats)

    neg = subs.add_parser("negcontrol",
                          help="prove the pipeline can fail, against the real compiler")
    neg.add_argument("--seed", type=int, default=424242)
    shared(neg)
    neg.set_defaults(run=cmd_negcontrol)

    probe = subs.add_parser("probe", help="check one assumption at a time")
    probe.add_argument("--only", help="a comma-separated list of probe names")
    shared(probe)
    probe.set_defaults(run=cmd_probe)

    syn = subs.add_parser(
        "syntax",
        help="programs differing only where it should not matter, which must "
             "agree on being accepted")
    syn.add_argument("--only", help="run only cases whose name contains this")
    shared(syn)
    syn.set_defaults(run=cmd_syntax)

    rest = subs.add_parser(
        "restyle",
        help="the same generated program spelled differently, which must "
             "compile and give the same answer")
    rest.add_argument("--count", type=int, default=20)
    rest.add_argument("--start", type=int, default=0)
    shared(rest)
    rest.set_defaults(run=cmd_restyle)

    loc = subs.add_parser(
        "localise",
        help="print every binding of a seed's program and say which one is "
             "wrong, instead of only that the checksum is")
    loc.add_argument("--seed", type=int, required=True)
    shared(loc)
    loc.set_defaults(run=cmd_localise)

    goals = subs.add_parser("goals", help="aggregate the open goals of a campaign")
    goals.add_argument("--findings", help="a findings folder (default: --work/findings)")
    goals.add_argument("--work", default=DEFAULT_WORK)
    goals.set_defaults(run=cmd_goals)

    table = subs.add_parser("table", help="the operator table")
    table.set_defaults(run=cmd_table)

    doctor = subs.add_parser("doctor", help="what this machine can judge")
    doctor.add_argument("--rattle-root", default=DEFAULT_ROOT)
    doctor.add_argument("--work", default=DEFAULT_WORK)
    doctor.set_defaults(run=cmd_doctor)
    return root


def main(argv: Optional[List[str]] = None) -> int:
    args = parser().parse_args(argv)
    return args.run(args)


if __name__ == "__main__":
    sys.exit(main())
