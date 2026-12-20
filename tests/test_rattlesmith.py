"""Self-tests. `python3 -m unittest discover -s tests` from the project root."""

import os
import random
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

from rattlesmith import antt, crate, emit, harness, mutate, ops, stats, wire
from rattlesmith.gen import Config, Generator, generate
from rattlesmith.ir import (Call, Const, Count, Filter, Fold, Mutate, Param,
                            Program, Pure, Var, checksum, eval_fn, eval_expr,
                            expected_stdout)
from rattlesmith.ops import I32, I32_MAX, I32_MIN, MASK32
from rattlesmith.reduce import shrink

ROOT = os.path.expanduser("~/Documents/code/rattle/rattle")


class TestOps(unittest.TestCase):
    def test_every_row_is_complete(self):
        for op in ops.OPS.values():
            names = ["a", "b", "c"][: len(op.params)]
            self.assertTrue(op.antt(*names))
            self.assertTrue(op.rust(*names))
            self.assertIn(op.tier, ("pinned", "documented", "guessed", "runtime"))
            if op.tier == "runtime":
                # No AnTT spelling, so it may only appear without contracts.
                self.assertIn("no spec", op.antt(*["a", "b"][:len(op.params)]))
            if op.tier == "pinned":
                self.assertTrue(op.cite, "a pinned row has to say where it came from")

    def test_python_matches_u32_wrapping(self):
        cases = [(0, 0), (1, ops.MASK32), (ops.MASK32, ops.MASK32), (7, 9)]
        for a, b in cases:
            self.assertEqual(ops.OPS["wrapping_add"].py(a, b), (a + b) % (1 << 32))
            self.assertEqual(ops.OPS["wrapping_sub"].py(a, b), (a - b) % (1 << 32))
            self.assertEqual(ops.OPS["saturating_sub"].py(a, b), max(a - b, 0))
            self.assertLessEqual(ops.OPS["saturating_add"].py(a, b), ops.MASK32)


class TestIntervals(unittest.TestCase):
    def test_a_let_carries_the_bit_derived_flag(self):
        """Resolved *through* the binding, because that is where it was lost.

        A let is read through a `Var`, whose flag defaulted to False, so an
        exact operator on a let-bound bit-derived value looked licensed. The
        earlier version of this check read the flag off the `Var` -- the very
        field that was not being propagated -- so it could not have failed.
        """
        from rattlesmith.ir import BIT_DERIVED, RANGE_LICENSED
        from rattlesmith.shapes import step_expr

        def tainted(expr, table):
            if isinstance(expr, Var):
                inner = table.get(expr.name)
                return tainted(inner, table) if inner is not None else False
            if isinstance(expr, Call):
                return (expr.op in BIT_DERIVED
                        or any(tainted(a, table) for a in expr.args))
            return False

        examined = 0
        for seed in range(400):
            for fn in generate(seed, Config()).functions:
                table = {}
                for step in getattr(fn, "lets", ()) or []:
                    expr = step_expr(step)
                    stack = [expr]
                    while stack:
                        node = stack.pop()
                        if isinstance(node, Call):
                            if node.op in RANGE_LICENSED:
                                examined += 1
                                for arg in node.args:
                                    self.assertFalse(tainted(arg, table),
                                                     "{} on a bit-derived value"
                                                     .format(node.op))
                            stack.extend(node.args)
                    if isinstance(step, tuple):
                        table[step[0]] = expr
        self.assertGreater(examined, 20, "nothing exact was generated to check")

    def test_exact_arithmetic_is_refused_on_a_bit_derived_bound(self):
        """The licence has to be one the prover can reconstruct.

        Suppressing the *claim* and the *hint* for a bit-counting bound was not
        enough while the bound still licensed an exact `*`: the obligation
        `(v8 * wrapping_mul) < 2 ^ 32` then rested on a fact nothing could
        supply. The operator itself has to be refused.
        """
        masked = Call("bit_or", [Call("mod_k", [Var("a"), Const(100)]),
                                 Call("mod_k", [Var("b"), Const(100)])])
        for op in ("add_exact", "sub_exact", "mul_exact"):
            with self.assertRaises(ValueError, msg=op):
                Call(op, [masked, Const(3)])
        # A divisor obligation is local, so it is unaffected.
        Call("mod_k", [masked, Const(7)])
        Call("shr_k", [masked, Const(3)])

    def test_exact_add_is_refused_on_unbounded_values(self):
        with self.assertRaises(ValueError):
            Call("add_exact", [Var("a"), Var("b")])

    def test_exact_add_is_allowed_once_bounded(self):
        bounded = Call("mod_k", [Var("a"), Const(100)])
        node = Call("add_exact", [bounded, bounded])
        self.assertEqual((node.lo, node.hi), (0, 198))

    def test_intervals_are_sound_on_random_programs(self):
        """Every claimed interval has to hold for real inputs."""
        rng = random.Random(0)
        for seed in range(40):
            prog = generate(seed)
            fns = {fn.name: fn for fn in prog.functions}
            for fn in prog.functions:
                if not isinstance(fn, Pure):
                    continue
                for _ in range(20):
                    env = {}
                    for p in fn.params:
                        env[p.name] = rng.randint(p.lo, p.hi)
                    for name, expr in fn.lets:
                        from rattlesmith.ir import eval_expr
                        value = eval_expr(expr, env, fns)
                        self.assertGreaterEqual(value, expr.lo)
                        self.assertLessEqual(value, expr.hi)
                        env[name] = value


class TestGenerator(unittest.TestCase):
    def test_the_seed_decides_everything(self):
        for seed in (0, 1, 99, 12345):
            left, right = generate(seed), generate(seed)
            self.assertEqual(emit.source(left, "rattle"), emit.source(right, "rattle"))
            self.assertEqual(checksum(left), checksum(right))

    def test_different_seeds_give_different_programs(self):
        sources = {emit.source(generate(s), "rattle") for s in range(25)}
        self.assertGreater(len(sources), 20)

    def test_wild_only_appears_when_asked(self):
        """No operator whose spec we only guessed shows up by default.

        The `guessed` tier is empty at the moment -- every operator's AnTT
        column is now either quoted from the library or taken from the docs --
        so this is vacuous today and load-bearing the next time a guess is
        added.
        """
        guessed = {op.name for op in ops.OPS.values() if op.tier == "guessed"}
        plain = "".join(emit.source(generate(s), "rattle") for s in range(30))
        for name in guessed:
            self.assertNotIn(ops.OPS[name].rust(*["a", "b"][:len(ops.OPS[name].params)]),
                             plain, name)
        wild = Config().with_wild()
        self.assertIn("guessed", wild.tiers)

    def test_a_fold_reads_its_element(self):
        for seed in range(60):
            for fn in generate(seed).functions:
                if isinstance(fn, Fold):
                    self.assertIn(fn.item, emit.render(fn.step, "rust"))


class TestEmitters(unittest.TestCase):
    def test_rust_and_rattle_agree_apart_from_contracts(self):
        # Seed-robust: an added operator shifts the RNG, so search a small
        # range for a program that states a contract rather than fix one seed.
        prog = next(p for p in (generate(i) for i in range(5, 60))
                    if "ensures" in emit.source(p, "rattle"))
        rattle = emit.source(prog, "rattle")
        rust = emit.source(prog, "rust")
        self.assertIn("ensures", rattle)
        self.assertNotIn("ensures", rust)
        self.assertNotIn("≡", rust)
        for fn in prog.functions:
            self.assertIn(fn.name, rust)
            self.assertIn(fn.name, rattle)

    def test_specs_name_every_function(self):
        """Every function that states a spec defines one, and vice versa.

        A schema that claims nothing is excluded on purpose -- see
        `antt.states_a_spec` -- so the test checks the predicate both ways
        rather than assuming every function is in it.
        """
        named = 0
        for seed in (6, 11, 23):
            prog = generate(seed)
            text = antt.specs_file(prog)
            source = emit.source(prog, "rattle")
            for fn in prog.functions:
                states = antt.states_a_spec(fn)
                # The left of the clause depends on the schema: a `Mutate`
                # states `p.new ≡ ..`, not `result ≡ ..`.
                clause = "specs.{}_spec".format(fn.name)
                if states:
                    self.assertIn("{}_spec".format(fn.name), text)
                    self.assertIn(clause, source)
                    named += 1
                else:
                    self.assertNotIn(clause, source)
        self.assertTrue(named, "no spec-stating function in those seeds")

    def test_every_loop_gets_an_invariant(self):
        for seed in range(40):
            prog = generate(seed)
            text = antt.invariants_file(prog)
            for fn in prog.functions:
                if isinstance(fn, (Fold, Filter)):
                    self.assertIn("loop-{}".format(fn.item), text)
                    self.assertIn("{}-given".format(fn.name), text)

    def test_filter_brings_its_append_lemma(self):
        for seed in range(40):
            prog = generate(seed)
            if any(isinstance(fn, Filter) for fn in prog.functions):
                proofs = antt.proofs_file(prog)
                self.assertIn("_spec-append", proofs)
                self.assertIn("ruleset default_tactic", proofs)
                # The lemma has to be defined above the rule set that cites it.
                self.assertLess(proofs.index("_spec-append"),
                                proofs.index("ruleset default_tactic"))
                return
        self.fail("no filter in the first 40 seeds")

    def test_specs_bind_every_name_they_use(self):
        """Inlined specs mention no let at all; let-style specs bind each one."""
        inline = fallback = 0
        for seed in range(60):
            for fn in generate(seed).functions:
                # `states_a_spec` rather than `isinstance`: a `bits` function
                # is a `Pure` in shape but defines no spec at all.
                if not isinstance(fn, Pure) or not antt.states_a_spec(fn):
                    continue
                body = antt.spec_of(fn).split("=", 1)[1]
                if "\n  let " in body:
                    fallback += 1
                    kind = "ℤ" if fn.kind == "signed" else "ℕ"
                    for name, _ in fn.lets:
                        if name in body:
                            self.assertIn("let {} : {} =".format(name, kind), body)
                else:
                    inline += 1
                    for name, _ in fn.lets:
                        self.assertNotIn(name, body,
                                         "a let leaked into an inlined spec")
        self.assertGreater(inline, 0)
        self.assertGreater(fallback, 0, "the size cap should fire sometimes")

    def test_a_let_chain_annotates_the_right_type(self):
        """A signed function's locals are ℤ, and the compiler checks it."""
        from rattlesmith.ir import Pure
        found = 0
        for seed in range(200):
            for fn in generate(seed).functions:
                if not (isinstance(fn, Pure) and fn.kind == "signed"):
                    continue
                text = antt.spec_of(fn, "let")
                for name, expr in fn.lets:
                    self.assertIn("let {} : ℤ =".format(name), text)
                    self.assertNotIn("let {} : ℕ =".format(name), text)
                found += 1
        self.assertGreater(found, 0)

    def test_spec_style_can_be_forced(self):
        fn = [f for f in generate(42).functions if isinstance(f, Pure)][0]
        self.assertIn("\n  let ", antt.spec_of(fn, "let"))


class TestSpecRendering(unittest.TestCase):
    """The fourth rendering, which nothing but the compiler used to read.

    The Rust twin is compiled and run against the oracle, and both come from one
    IR. The AnTT specification is read by the compiler alone, so a mistake in it
    surfaced only as a failed proof -- indistinguishable, at first glance, from
    the prover being incomplete. This reads the term back and evaluates it.
    """

    def test_the_spec_agrees_with_the_oracle(self):
        from rattlesmith.speceval import disagreements
        bad = []
        for seed in range(150):
            bad.extend(disagreements(generate(seed, Config()), seed=seed))
        self.assertEqual(bad, [])

    def test_it_agrees_under_swarm_and_wild_too(self):
        from rattlesmith.speceval import disagreements
        bad = []
        for seed in range(60):
            bad.extend(disagreements(generate(seed, Config().with_wild(),
                                              swarm=True), seed=seed))
        self.assertEqual(bad, [])

    def test_the_reader_knows_the_operators_we_emit(self):
        """A name the reader cannot read is a blind spot, not a pass."""
        from rattlesmith.speceval import evaluate
        cases = [
            ("((a + b) % (2 ^ 32))", {"a": 0xFFFFFFFF, "b": 1}, 0),
            ("((2 ^ 32) - 1 - a)", {"a": 5}, 0xFFFFFFFA),
            ("(cond ((leb a b) && (leb b b)) a b)", {"a": 3, "b": 9}, 3),
            ("(cond ((ltb b a) || (eqb a a)) a b)", {"a": 3, "b": 9}, 3),
            ("(min (a + b) ((2 ^ 32) - 1))", {"a": 0xFFFFFFFF, "b": 10}, 0xFFFFFFFF),
            ("(count_ones 32 a)", {"a": 255}, 8),
            ("(wrapped 32 (a +ℤ b))", {"a": 2147483647, "b": 1}, -2147483648),
        ]
        for term, env, want in cases:
            self.assertEqual(evaluate(term, env), want, term)


class TestOracle(unittest.TestCase):
    def test_checksum_is_stable_and_printable(self):
        prog = generate(8)
        self.assertRegex(expected_stdout(prog), r"^checksum [0-9a-f]{16}\n$")

    def test_oracle_file_matches_the_program(self):
        prog = generate(9)
        data = crate.oracle(prog)
        self.assertEqual(data["stdout"], expected_stdout(prog))
        self.assertEqual(len(data["calls"]), len(prog.calls))


class TestMutants(unittest.TestCase):
    def test_a_mutant_really_differs(self):
        rng = random.Random(3)
        found = 0
        for seed in range(25):
            prog = generate(seed)
            for mutant in mutate.mutants(prog, rng, limit=0):
                if mutant.kind in ("spec_shift", "code_shift"):
                    self.assertTrue(mutate._differs(mutant.code, mutant.spec),
                                    "an equivalent mutant would be a false alarm")
                    found += 1
        self.assertGreater(found, 0)

    def test_the_difference_verdict_is_reproducible(self):
        """Whether a mutant differs decides whether we cry unsoundness."""
        rng = random.Random(11)
        for seed in range(15):
            prog = generate(seed)
            for mutant in mutate.mutants(prog, rng, limit=0):
                if mutant.kind in ("spec_shift", "code_shift"):
                    first = mutate._differs(mutant.code, mutant.spec)
                    second = mutate._differs(mutant.code, mutant.spec)
                    self.assertEqual(first, second)

    def test_only_schemas_that_state_a_spec_are_mutated(self):
        """A derived contract cannot be made false by changing the code.

        `Relate` writes its contract in the .rt from its own intervals, so
        changing the code recomputes the bound and the program stays correct;
        `Shape` and `Flow` write no contract at all. Mutating those produced two
        reports of compiler unsoundness that were entirely my own doing.
        """
        from rattlesmith.ir import Flow, Relate, Shape
        from rattlesmith.mutate import _nodes, _states_its_spec
        # Shape and Flow state no contract, so they never yield mutation
        # targets. (A relate program may fall back to pure functions, which are
        # legitimately mutatable, so relate as a whole is not asserted empty --
        # the invariant is that Shape/Flow functions themselves contribute
        # none, checked over a seed range for robustness.)
        for schema in ("shape", "flow"):
            for i in range(6, 40):
                prog = generate(i, Config(schemas=(schema,), contracts=False))
                self.assertEqual(_nodes(prog), [], "{} seed {}".format(schema, i))
            kinds = {m.kind for m in mutate.mutants(prog, random.Random(1), limit=0)}
            self.assertNotIn("spec_shift", kinds, schema)
            self.assertNotIn("code_shift", kinds, schema)
        # ...and a schema that does state its spec is still mutated.
        self.assertTrue(_nodes(generate(2, Config(schemas=("pure",)))))
        # A Relate function writes a derived bound, so it is not a mutation
        # target. Find an actual Relate function (relate can fall back to pure).
        relate_fn = next(
            (f for i in range(6, 80)
             for f in generate(i, Config(schemas=("relate",))).functions
             if isinstance(f, Relate)), None)
        self.assertIsNotNone(relate_fn, "no Relate function in the seed range")
        self.assertFalse(_states_its_spec(relate_fn))

    def test_canaries_are_always_present(self):
        kinds = set()
        for seed in range(10):
            for mutant in mutate.mutants(generate(seed), random.Random(seed), limit=0):
                kinds.add(mutant.kind)
        self.assertIn("canary_false", kinds)
        self.assertIn("canary_overflow", kinds)

    def test_weakened_invariants_are_trivial_but_still_typecheck(self):
        """A measure is a ℕ, so `⊤` there is a type error, not a weaker claim."""
        for seed in range(40):
            text = antt.invariants_file(generate(seed))
            if "-measure" not in text:
                continue
            weak = crate._weaken(text)
            self.assertIn("λ now. ⊤;", weak)
            for line in weak.splitlines():
                if "-measure" in line:
                    self.assertNotIn("⊤", line)
            return
        self.fail("no measure in the first 40 seeds")


class TestReducer(unittest.TestCase):
    def _seed_with_a_filter(self):
        for seed in range(60):
            prog = generate(seed)
            if any(isinstance(f, Filter) for f in prog.functions) and prog.size() > 8:
                return prog
        self.fail("no filter in the first 60 seeds")

    def test_reduction_keeps_the_property_and_shrinks(self):
        prog = self._seed_with_a_filter()
        small = shrink(prog, lambda p: any(isinstance(f, Filter) for f in p.functions))
        self.assertLess(small.size(), prog.size())
        self.assertTrue(any(isinstance(f, Filter) for f in small.functions))
        self.assertTrue(small.calls)
        checksum(small)  # the oracle still works on the reduced program

    def test_reduction_never_breaks_the_interval_analysis(self):
        from rattlesmith.reduce import _candidates
        for seed in range(12):
            prog = generate(seed)
            for candidate in _candidates(prog):
                mutate._refresh(candidate)  # raises if an exact op became unsafe


class TestCrateLayout(unittest.TestCase):
    def test_every_file_a_crate_needs(self):
        prog = generate(2)
        with tempfile.TemporaryDirectory() as folder:
            crate.write_crate(folder, prog, ROOT)
            for name in ("MODULE.bazel", "BUILD.bazel", "src/main.rt",
                         "specs/Lib.antt", "proofs/Lib.antt", "twin/main.rs",
                         "oracle.json"):
                self.assertTrue(os.path.exists(os.path.join(folder, name)), name)
            with open(os.path.join(folder, "BUILD.bazel")) as handle:
                self.assertIn('name = "{}"'.format(prog.crate), handle.read())


class TestWorkspace(unittest.TestCase):
    """Every crate in one Bazel module, or the library is rebuilt per seed."""

    def test_a_campaign_puts_crates_in_one_module(self):
        from rattlesmith.drive import Options, _place
        with tempfile.TemporaryDirectory() as folder:
            opts = Options(rattle_root=ROOT, work=folder)
            first = _place(opts, os.path.join(folder, "seed-1"), "base")
            second = _place(opts, os.path.join(folder, "seed-2"), "base")
            self.assertEqual(first.root, second.root)
            self.assertEqual(first.root, opts.workspace)
            self.assertNotEqual(first.package, second.package)
            self.assertEqual(first.package, "seed-1/base")

    def test_each_worker_gets_its_own_workspace(self):
        """Bazel locks a workspace, so workers must not share one."""
        from rattlesmith.drive import Options, _place
        with tempfile.TemporaryDirectory() as folder:
            opts = Options(rattle_root=ROOT, work=folder)
            first = _place(opts.for_slot(0), os.path.join(folder, "s"), "base")
            second = _place(opts.for_slot(3), os.path.join(folder, "s"), "base")
            self.assertNotEqual(first.root, second.root)
            self.assertEqual(first.package, second.package)
            # ...but they share the cache that holds the built library.
            self.assertEqual(opts.for_slot(0).disk_cache,
                             opts.for_slot(3).disk_cache)

    def test_separate_modules_stay_separate(self):
        from rattlesmith.drive import Options, _place
        with tempfile.TemporaryDirectory() as folder:
            opts = Options(rattle_root=ROOT, work=folder, shared_workspace=False)
            spot = _place(opts, os.path.join(folder, "seed-1"), "base")
            self.assertEqual(spot.package, "")
            self.assertEqual(spot.root, spot.folder)

    def test_a_package_has_no_module_file_of_its_own(self):
        prog = generate(2)
        with tempfile.TemporaryDirectory() as folder:
            crate.write_crate(folder, prog, ROOT, standalone=False)
            self.assertFalse(os.path.exists(os.path.join(folder, "MODULE.bazel")))
            self.assertTrue(os.path.exists(os.path.join(folder, "BUILD.bazel")))

    def test_the_disk_cache_is_not_nested_in_the_work_directory(self):
        """A triage run in another directory must not lose the library build."""
        from rattlesmith.drive import Options
        with tempfile.TemporaryDirectory() as folder:
            first = Options(rattle_root=ROOT, work=os.path.join(folder, "a"))
            second = Options(rattle_root=ROOT, work=os.path.join(folder, "b"))
            self.assertEqual(first.disk_cache, second.disk_cache)
            self.assertNotIn(first.work, first.disk_cache)

    def test_the_workspace_shares_a_disk_cache(self):
        with tempfile.TemporaryDirectory() as folder:
            crate.write_workspace(folder, ROOT, os.path.join(folder, "disk"))
            with open(os.path.join(folder, ".bazelrc")) as handle:
                self.assertIn("--disk_cache=", handle.read())


class TestCampaignControl(unittest.TestCase):
    def test_a_campaign_can_be_stopped_by_pid(self):
        """`pkill -f` matches the launching shell, so a pid file is the way."""
        import inspect
        from rattlesmith import cli
        source = inspect.getsource(cli.cmd_fuzz)
        self.assertIn("campaign.pid", source)
        self.assertIn("os.getpid()", source)


class TestFingerprints(unittest.TestCase):
    def test_paths_and_numbers_do_not_change_a_fingerprint(self):
        left = harness.Report(1, "a", "/tmp/a")
        left.steps.append(harness.Step("x", harness.BUILD_FAIL,
                                       "error at /tmp/seed-1/src/main.rt:17: bad"))
        right = harness.Report(2, "b", "/tmp/b")
        right.steps.append(harness.Step("x", harness.BUILD_FAIL,
                                        "error at /tmp/seed-2/src/main.rt:99: bad"))
        self.assertEqual(left.fingerprint(), right.fingerprint())

    def test_an_accepted_mutant_is_unsound(self):
        shell = harness.Shell(0, "", "", 1.0)
        self.assertEqual(harness.classify_build(shell, expect="reject").outcome,
                         harness.UNSOUND)
        self.assertEqual(harness.classify_build(shell, expect="accept").outcome,
                         harness.OK)

    def test_a_mutant_rejected_for_the_wrong_reason_is_flagged(self):
        """A canary that fails to parse proves nothing about the prover."""
        goal = harness.Shell(1, "", "error: open goal returns", 1.0)
        self.assertEqual(harness.classify_build(goal, expect="reject").outcome,
                         harness.OK)
        syntax = harness.Shell(1, "", "error: expected `;`, found `}`", 1.0)
        self.assertEqual(harness.classify_build(syntax, expect="reject").outcome,
                         harness.BUILD_FAIL)

    def test_the_runner_is_never_invented(self):
        """A list with a None in it used to take out a campaign worker."""
        bare = {"rustc": None, "bazel": None, "rattle": None, "qemu": None}
        for policy in ("auto", "always", "never"):
            runner = harness.runner_for(bare, policy)
            self.assertNotIn(None, runner or [])
        with_qemu = dict(bare, qemu="/usr/bin/qemu-x86_64")
        if not harness.host_runs_x86_linux():
            self.assertEqual(harness.runner_for(with_qemu), ["/usr/bin/qemu-x86_64"])
            self.assertIsNone(harness.runner_for(bare, "auto"))
        self.assertIsNone(harness.runner_for(with_qemu, "never"))

    def test_a_crash_outranks_a_rejection(self):
        shell = harness.Shell(101, "", "thread 'main' panicked at compiler/x.rt:9", 1.0)
        self.assertEqual(harness.classify_build(shell, expect="accept").outcome,
                         harness.COMPILER_CRASH)
        self.assertEqual(harness.classify_build(shell, expect="reject").outcome,
                         harness.COMPILER_CRASH)


class TestSchemas(unittest.TestCase):
    """Each schema has to reach every emitter, not just the Rattle one."""

    ALL = ("pure", "fold", "filter", "signed", "mutate", "count", "relate")

    def test_every_schema_emits_code_a_spec_and_json(self):
        for schema in self.ALL:
            prog = generate(7, Config(schemas=(schema,), functions=(1, 1)))
            self.assertTrue(prog.functions, schema)
            for dialect in ("rattle", "rust"):
                self.assertIn(prog.functions[0].name,
                              emit.source(prog, dialect), (schema, dialect))
            if schema != "relate":
                self.assertIn("_spec", antt.specs_file(prog), schema)
            else:
                # Its contract is written out in the clause: nothing to define.
                self.assertNotIn("abbrev", antt.specs_file(prog))
            back = wire.from_json(wire.to_json(prog))
            self.assertEqual(emit.source(prog, "rattle"),
                             emit.source(back, "rattle"), schema)
            self.assertEqual(checksum(prog), checksum(back), schema)
            self.assertEqual([f.kind for f in prog.functions],
                             [f.kind for f in back.functions], schema)

    def test_a_mut_contract_talks_about_change(self):
        prog = generate(2, Config(schemas=("mutate",), functions=(1, 1)))
        source = emit.source(prog, "rattle")
        self.assertIn("&mut u32", source)
        self.assertIn(".new ≡ specs.", source)
        self.assertIn(".old ", source)

    def test_a_relational_contract_states_a_property(self):
        # Seed-robust: find a seed whose single relate function states a bound
        # (relate can fall back to pure, which does not).
        for i in range(6, 80):
            prog = generate(i, Config(schemas=("relate",), functions=(1, 1)))
            source = emit.source(prog, "rattle")
            if "ensures bounds {" in source:
                break
        else:
            self.skipTest("no relate-bounds program in the seed range")
        fn = prog.functions[0]
        self.assertIn("ensures bounds {", source)
        self.assertNotIn("{}_spec".format(fn.name), source)
        # ...and nothing is defined for it in the specs file.
        self.assertNotIn("{}_spec".format(fn.name), antt.specs_file(prog))
        twin = emit.source(prog, "rust")
        for claim in fn.claims:
            self.assertIn("debug_assert!", twin)

    def test_no_claim_rests_on_a_bit_counting_argument(self):
        """A true bound the tactic cannot reach is not fit for a contract.

        `a | b` fits in the wider operand's bits, so the interval analysis
        bounds it by that mask for free. The prover has no route to that fact
        and answers such a goal with an impossible counterexample -- which the
        skill says to read as a missing fact. Three campaign seeds died on it.
        """
        from rattlesmith.ir import Relate
        for seed in range(80):
            for fn in generate(seed, Config(schemas=("relate",))).functions:
                if not isinstance(fn, Relate):
                    continue
                if getattr(fn.result, "bit_derived", False):
                    for claim in fn.claims:
                        # A fact from the operator table is backed by the
                        # library's own `ensures` and stays; only the ones the
                        # interval analysis invented are dropped.
                        self.assertNotEqual(claim.why, "from the interval analysis",
                                            claim.antt)

    def test_every_claim_holds_on_real_inputs(self):
        """The claims are the contract, so they had better be true."""
        from rattlesmith.ir import Relate, eval_expr
        rng = random.Random(0)
        checked = 0
        for seed in range(60):
            prog = generate(seed, Config(schemas=("relate",)))
            fns = {f.name: f for f in prog.functions}
            for fn in prog.functions:
                if not isinstance(fn, Relate):
                    continue
                for _ in range(40):
                    env = {p.name: rng.randint(p.lo, p.hi) for p in fn.params}
                    for name, expr in fn.lets:
                        env[name] = eval_expr(expr, env, fns)
                    outcome = eval_expr(fn.result, env, fns)
                    scope = dict(env, result=outcome)
                    for claim in fn.claims:
                        # The Rust spelling is close enough to Python for the
                        # comparisons and `min`/`max` methods we generate.
                        text = claim.rust
                        for name in env:
                            text = text.replace("{}.min(".format(name),
                                                "min({},".format(name))
                            text = text.replace("{}.max(".format(name),
                                                "max({},".format(name))
                        self.assertTrue(eval(text, {"min": min, "max": max}, scope),
                                        (claim.antt, scope))
                        checked += 1
        self.assertGreater(checked, 100)

    def test_a_counted_loop_brings_a_measure_and_a_bound(self):
        prog = generate(3, Config(schemas=("count",), functions=(1, 1)))
        fn = prog.functions[0]
        source = emit.source(prog, "rattle")
        self.assertIn("while {} < {}".format(fn.index, fn.limit), source)
        self.assertIn("requires {{ {} < {}".format(fn.limit, fn.bound), source)
        invariants = antt.invariants_file(prog)
        self.assertIn("loop-{}-measure".format(fn.index), invariants)
        self.assertIn("now.{} ≤ now.{}".format(fn.index, fn.limit), invariants)
        self.assertIn("{}_go".format(fn.name), antt.specs_file(prog))

    def test_a_counted_loop_never_runs_past_its_bound(self):
        """`i = i + 1` is exact, so the call site has to respect the bound."""
        for seed in range(40):
            prog = generate(seed, Config(schemas=("count",)))
            for site in prog.calls:
                fn = prog.by_name(site.fn)
                self.assertLess(site.args[0], fn.bound)


class TestFlow(unittest.TestCase):
    """Statements: the shapes taken from the Move compiler's regression corpus."""

    CFG = Config(schemas=("flow",), contracts=False)

    def test_every_pattern_from_the_corpus_appears(self):
        from rattlesmith.stats import _flow_marks
        from rattlesmith.ir import Flow
        marks = set()
        for seed in range(120):
            for fn in generate(seed, self.CFG).functions:
                if isinstance(fn, Flow):
                    marks |= _flow_marks(fn.body)
        for wanted in ("reassignment", "shadowed name", "loop with assignment",
                       "branch assigns on one side", "both branches assign"):
            self.assertIn(wanted, marks)

    def test_an_assigned_parameter_is_declared_mutable(self):
        """Under-marking is an error; over-marking is only a warning."""
        from rattlesmith.emit import _reassigned
        from rattlesmith.ir import Flow
        for seed in range(120):
            prog = generate(seed, self.CFG)
            source = emit.source(prog, "rust")
            for fn in prog.functions:
                if not isinstance(fn, Flow):
                    continue
                changed = _reassigned(fn.body)
                for p in fn.params:
                    if p.name in changed:
                        self.assertIn("mut {}: u32".format(p.name), source)

    def test_continue_does_not_skip_the_counter_twice(self):
        """The body steps the counter, then jumps past the loop's own step."""
        from rattlesmith import flow as flow_mod
        from rattlesmith.ir import Call, Const, Var
        body = [flow_mod.If(Call("eq", [Var("i", "u32", 0, 4), Const(0)]),
                            [flow_mod.Assign("i", Call("wrapping_add",
                                                       [Var("i", "u32", 0, 4),
                                                        Const(1)])),
                             flow_mod.Continue()]),
                flow_mod.Assign("n", Call("wrapping_add",
                                          [Var("n", "u32", 0, 99), Const(1)]))]
        env = {"n": 0}
        flow_mod.run([flow_mod.While("i", 4, body)], env)
        # i = 0 jumps; 1, 2, 3 each add one.
        self.assertEqual(env["n"], 3)

    def test_the_flow_oracle_survives_a_round_trip(self):
        for seed in range(20):
            prog = generate(seed, self.CFG)
            back = wire.from_json(wire.to_json(prog))
            self.assertEqual(emit.source(prog, "rust"), emit.source(back, "rust"))
            self.assertEqual(checksum(prog), checksum(back))


class TestEvaluationOrder(unittest.TestCase):
    """Effects inside an expression, where the order of evaluation decides."""

    def test_the_lazy_operators_stay_lazy(self):
        """An effect on a side never taken must not happen in the oracle."""
        from rattlesmith.ir import GlobalGet, eval_expr
        glob = {"G0": 0}
        never = Call("and", [Call("lt", [Const(5), Const(1)]),
                             Call("eq", [GlobalGet("G0"), Const(0)])])
        self.assertFalse(eval_expr(never, dict(glob), None, glob))
        always = Call("or", [Call("lt", [Const(1), Const(5)]),
                             Call("eq", [GlobalGet("G0"), Const(9)])])
        self.assertTrue(eval_expr(always, dict(glob), None, glob))

    def test_a_read_after_a_nested_write_sees_the_new_value(self):
        """The bug this found: reads came from a snapshot taken at entry.

        A pure function calls one that stores to a static, then reads the
        static again in the same body. Rust reads the stored value; the oracle
        used to read the one from before the call.
        """
        from rattlesmith.ir import (CallSite, Flow, FnCall, GlobalGet, Param,
                                    Program, Pure, checksum)
        from rattlesmith import flow as flow_mod
        writer = Flow(name="writer", params=[Param("a", "u32", 0, ops.MASK32)],
                      body=[flow_mod.GlobalSet("G0", Var("a", "u32", 0, ops.MASK32))],
                      result=Const(0))
        reader = Pure(name="reader", params=[],
                      lets=[("v", FnCall("writer", [Const(77)]))],
                      result=GlobalGet("G0"))
        prog = Program(seed=0, crate="c", functions=[writer, reader],
                       calls=[CallSite("reader", [])])
        prog.globals = ["G0"]
        fns = {f.name: f for f in prog.functions}
        glob = {"G0": 0}
        self.assertEqual(eval_fn(reader, [], fns, glob), 77)
        self.assertEqual(glob["G0"], 77)
        checksum(prog)

    def test_a_call_in_an_expression_may_have_effects(self):
        from rattlesmith.ir import Flow, FnCall
        cfg = Config(contracts=False, schemas=("flow", "pure"),
                     globals_count=(1, 2), functions=(3, 4), call_in_expr=0.6)
        for seed in range(60):
            prog = generate(seed, cfg)
            flows = {f.name for f in prog.functions if isinstance(f, Flow)}

            def walk(expr):
                if isinstance(expr, FnCall) and expr.fn in flows:
                    return True
                return any(walk(child) for child in expr.children())

            from rattlesmith.stats import _expressions
            for fn in prog.functions:
                if any(walk(e) for e in _expressions(fn)):
                    return
        self.fail("no effectful call inside an expression in 60 seeds")


class TestGlobals(unittest.TestCase):
    """Shared state: the thing that makes calls affect each other."""

    CFG = Config(contracts=False, globals_count=(2, 2), schemas=("flow",),
                 functions=(2, 2), calls=(3, 3))

    def test_the_statics_are_declared_and_used(self):
        prog = generate(5, self.CFG)
        self.assertEqual(len(prog.globals), 2)
        for dialect in ("rattle", "rust"):
            source = emit.source(prog, dialect)
            self.assertIn("use std::sync::atomic::{AtomicU32, Ordering};", source)
            for name in prog.globals:
                self.assertIn("static {}: AtomicU32 = AtomicU32::new(0);".format(name),
                              source)
            self.assertIn(".load(Ordering::Relaxed)", source)

    def test_the_crate_asks_for_const_eval(self):
        """A static that calls the library needs it, per the reference."""
        prog = generate(5, self.CFG)
        self.assertIn("const_eval = True", crate.build_bazel(prog))
        plain = generate(5, Config(contracts=False))
        self.assertNotIn("const_eval", crate.build_bazel(plain))

    def test_the_final_state_is_part_of_the_answer(self):
        """Otherwise a store the compiler drops would go unnoticed."""
        prog = generate(5, self.CFG)
        source = emit.source(prog, "rust")
        for name in prog.globals:
            self.assertIn("h = mix(h, {}.load(Ordering::Relaxed) as u64);".format(name),
                          source)

    def test_order_of_calls_matters(self):
        """Shared state means a call depends on the ones before it."""
        import copy
        for seed in range(40):
            prog = generate(seed, self.CFG)
            if len(prog.calls) < 2 or not prog.globals:
                continue
            flipped = copy.deepcopy(prog)
            flipped.calls = list(reversed(flipped.calls))
            if checksum(prog) != checksum(flipped):
                return
        self.fail("reordering the calls never changed the answer")

    def test_a_call_inside_an_expression_sees_the_same_state(self):
        for seed in range(60):
            prog = generate(seed, Config(contracts=False, globals_count=(1, 2)))
            checksum(prog)       # raised KeyError before the state was threaded
            crate.oracle(prog)


class TestRecursion(unittest.TestCase):
    CFG = Config(contracts=False, schemas=("recurse",), functions=(1, 2))

    def test_the_counter_steps_without_an_obligation(self):
        """`wrapping_sub`, not `-`: the branch proves it nonzero, the interval
        analysis cannot see that, and licensing an obligation on reasoning the
        generator cannot hand over is the mistake that cost four passes."""
        for seed in range(40):
            prog = generate(seed, self.CFG)
            source = emit.source(prog, "rattle")
            for fn in prog.functions:
                if fn.kind != "recurse":
                    continue
                self.assertIn("{}.wrapping_sub(1)".format(fn.counter), source)
                self.assertNotIn("{} - 1".format(fn.counter), source)

    def test_every_call_site_terminates(self):
        from rattlesmith.ir import Recurse
        for seed in range(60):
            prog = generate(seed, self.CFG)
            for site in prog.calls:
                fn = prog.by_name(site.fn)
                if isinstance(fn, Recurse):
                    self.assertLessEqual(site.args[0], fn.bound)

    def test_the_oracle_matches_the_emitted_recursion(self):
        """The oracle unrolls a loop; the program recurses. Same answer."""
        from rattlesmith.ir import Recurse, eval_fn
        for seed in range(40):
            prog = generate(seed, self.CFG)
            fns = {f.name: f for f in prog.functions}
            for fn in prog.functions:
                if not isinstance(fn, Recurse):
                    continue
                for n in range(fn.bound + 1):
                    expected = eval_fn(fn, [n, 7], fns)
                    self.assertIsInstance(expected, int)
                    self.assertLessEqual(expected, 0xFFFFFFFF)


class TestFloats(unittest.TestCase):
    """IEEE semantics, where "identical" has to mean identical."""

    CFG = Config(contracts=False, schemas=("floats",), functions=(1, 2))

    def test_the_sign_of_zero_survives_floor_and_trunc(self):
        """`(-0.5).trunc()` is `-0.0`; Python's `int()` throws that away."""
        from rattlesmith.floats import OPS, to_bits
        trunc, floor = OPS["trunc_f"][2], OPS["floor_f"][2]
        self.assertEqual(to_bits(trunc(-0.5)), to_bits(-0.0))
        self.assertEqual(to_bits(floor(-0.0)), to_bits(-0.0))
        self.assertEqual(to_bits(trunc(0.5)), to_bits(0.0))
        self.assertEqual(floor(-1.5), -2.0)
        self.assertEqual(trunc(-1.5), -1.0)

    def test_negation_is_not_generated(self):
        """It makes negative zero, and min/max on signed zeros is unspecified."""
        from rattlesmith.floats import OPS
        self.assertNotIn("neg_f", OPS)

    def test_a_divisor_is_never_zero(self):
        from rattlesmith.floats import FloatExpr, Floats
        for seed in range(80):
            for fn in generate(seed, self.CFG).functions:
                if not isinstance(fn, Floats):
                    continue
                stack = [e for _, e in fn.lets] + [fn.result]
                while stack:
                    node = stack.pop()
                    if node.kind == "op" and node.op == "div_f":
                        divisor = node.args[1]
                        self.assertEqual(divisor.kind, "from_arg")
                        self.assertGreaterEqual(divisor.offset, 1)
                    stack.extend(node.args)

    def test_a_literal_carries_its_type(self):
        """`43.0.max(x)` is an ambiguous numeric type and rustc refuses it."""
        from rattlesmith.floats import FloatExpr, render
        self.assertEqual(render(FloatExpr("literal", value=43.0), "rust"),
                         "43.0f64")

    def test_the_result_reaches_the_checksum_as_bits(self):
        """A plain `f64` folds its bits straight in; a `MaybeNan` one cannot.

        A NaN payload and the sign of a zero are unspecified, so a `MaybeNan`
        result goes through `nan_bits` first.
        """
        plain = maybe_nan = 0
        widths = set()
        for seed in range(120):
            prog = generate(seed, self.CFG)
            floats = [fn for fn in prog.functions if fn.kind == "floats"]
            if not floats or not prog.calls:
                continue
            source = emit.source(prog, "rust")
            called = {site.fn for site in prog.calls}
            for fn in floats:
                if fn.name not in called:
                    continue
                if fn.nan:
                    helper = "nan_bits32" if fn.width == "f32" else "nan_bits"
                    self.assertIn("{}({}(".format(helper, fn.name), source)
                    # The helper that is called has to exist, at that width.
                    self.assertIn("fn {}(v: {})".format(helper, fn.width),
                                  source)
                    widths.add(fn.width)
                    maybe_nan += 1
                else:
                    # A plain `f64` now folds through `nan_bits` too: a zero
                    # out of `min`/`max` has an unspecified sign, and
                    # `to_bits` on `-0.0` would disagree with rustc on one bit.
                    self.assertIn("nan_bits({}(".format(fn.name), source)
                    plain += 1
        self.assertTrue(plain, "no plain f64 function was checked")
        self.assertTrue(maybe_nan, "no MaybeNan function was checked")
        self.assertEqual(widths, {"f32", "f64"}, "both widths should appear")


class TestSpecPredicate(unittest.TestCase):
    """`states_a_spec` has to agree with what `spec_of` actually emits.

    Two schemas were silently misclassified because an edit to the predicate
    matched nothing: `Narrow` and `Simd` both counted as claiming while
    defining no spec, which would let a claiming caller name a spec that does
    not exist -- the same break `MaybeNan` and `flow` each caused before. This
    checks the invariant rather than the list, so a schema added later is
    covered without anyone remembering to come back here.
    """

    def test_spec_emission_matches_the_predicate(self):
        from rattlesmith.gen import Config
        cfg = Config(narrow_widths=True, simd_lanes=True)
        seen = set()
        for seed in range(250):
            for fn in generate(seed, cfg, swarm=(seed % 3 == 0)).functions:
                seen.add(getattr(fn, "kind", "?"))
                claims = antt.states_a_spec(fn)
                defines = bool(antt.spec_of(fn))
                self.assertEqual(
                    claims, defines,
                    "{} ({}): states_a_spec={} but spec_of gives {}".format(
                        fn.name, getattr(fn, "kind", "?"), claims,
                        "a spec" if defines else "nothing"))
        # And the check has to have seen the schemas, or it proves nothing.
        self.assertGreaterEqual(len(seen), 10,
                                "only saw {}".format(sorted(seen)))

    def test_a_claiming_caller_never_calls_a_silent_one(self):
        """The caller's spec has to name its callee's."""
        from rattlesmith.gen import Config
        from rattlesmith.ir import FnCall
        from rattlesmith.stats import _expressions
        cfg = Config(narrow_widths=True, simd_lanes=True)
        for seed in range(250):
            prog = generate(seed, cfg)
            by_name = {fn.name: fn for fn in prog.functions}
            for fn in prog.functions:
                if not antt.states_a_spec(fn):
                    continue
                for root in _expressions(fn):
                    stack = [root]
                    while stack:
                        node = stack.pop()
                        if isinstance(node, FnCall) and node.fn in by_name:
                            self.assertTrue(
                                antt.states_a_spec(by_name[node.fn]),
                                "{} states a spec and calls silent {}".format(
                                    fn.name, node.fn))
                        stack.extend(node.children())


class TestHostResources(unittest.TestCase):
    """The campaign must not be able to take its host down again.

    Three separate faults did, and each had no test: bazel output bases that
    were never removed (171, of which 129 orphaned, most of a terabyte),
    concurrency bounded by cores while the binding constraint was memory
    (sixteen compilers at ~6 GB on a 93 GB host), and `rattle` processes
    outliving the harness that spawned them.
    """

    def _options(self, work):
        from rattlesmith.drive import Options
        return Options(rattle_root=".", work=work, config=Config())

    def test_workspaces_do_not_multiply_with_campaigns(self):
        """Bazel keys an output base by workspace path, and each is gigabytes.

        Nested under `--work`, every campaign invented a fresh set, and
        deleting the campaign tree never removed them.
        """
        slots = range(8)
        first = {self._options("/tmp/huntA").for_slot(s).workspace for s in slots}
        second = {self._options("/tmp/huntB").for_slot(s).workspace for s in slots}
        self.assertEqual(first, second,
                         "two campaigns must reuse the same workspace paths")
        self.assertEqual(len(first), len(list(slots)),
                         "one workspace per slot, no more")
        for path in first:
            self.assertNotIn("huntA", path)
            self.assertNotIn("huntB", path)

    def test_the_disk_cache_is_bounded(self):
        """It had no bound by default and reached 107G while the campaign's own
        artifacts were 137M."""
        from rattlesmith.crate import bazelrc
        text = bazelrc("/tmp/disk")
        self.assertIn("--experimental_disk_cache_gc_max_size=", text)
        self.assertIn("--experimental_disk_cache_gc_max_age=", text)

    def test_bazel_is_bounded_by_memory_not_only_cores(self):
        """Capping cores does not stop a host running out of memory, which is
        what made it unreachable. Bazel has to be told the memory budget or it
        schedules on the core count alone."""
        from rattlesmith.crate import bazelrc
        text = bazelrc("/tmp/disk")
        self.assertIn("--local_resources=memory=", text)
        self.assertIn("--jobs=", text)

    def test_a_passing_seed_leaves_nothing_behind(self):
        """`discard` was right and insufficient; it must still be right."""
        import tempfile
        from rattlesmith.drive import discard
        from rattlesmith.harness import Report
        with tempfile.TemporaryDirectory() as root:
            crate = os.path.join(root, "workspace-0", "seed-00000001", "base")
            os.makedirs(os.path.join(crate, "src"))
            open(os.path.join(crate, "src", "main.rt"), "w").write("fn main() {}\n")
            directory = os.path.join(root, "seed-00000001")
            os.makedirs(directory)
            report = Report(seed=1, crate="c", directory=directory)
            report.crates.append(crate)
            discard(report)
            self.assertFalse(os.path.exists(crate))
            self.assertFalse(os.path.exists(directory))
            # and the empty `seed-N` shell above the crate
            self.assertFalse(os.path.exists(os.path.dirname(crate)))


class TestObservability(unittest.TestCase):
    """What the generator produces has to be visible in the checksum.

    A binding the result never reads, or an operator whose two operands are the
    same expression, cannot show a miscompilation. These are the measurements
    that said so, kept as tests so they cannot drift back.
    """

    def test_every_float_binding_reaches_the_result(self):
        from rattlesmith.floats import Floats
        from rattlesmith.gen import Config
        live = dead = 0
        for seed in range(300):
            for mode in (Config(schemas=("floats",), maybe_nan=1.0),
                         Config(schemas=("floats",), contracts=False)):
                for fn in generate(seed, mode).functions:
                    if not isinstance(fn, Floats):
                        continue
                    used = set()

                    def walk(node):
                        if node.kind == "local":
                            used.add(node.name)
                        for child in node.args:
                            walk(child)

                    walk(fn.result)
                    for name, body in reversed(list(fn.lets)):
                        if name in used:
                            live += 1
                            walk(body)
                        else:
                            dead += 1
        self.assertTrue(live, "no float bindings were generated at all")
        self.assertEqual(dead, 0, "{} float bindings are dead".format(dead))

    def test_no_comparison_has_identical_operands(self):
        """`x < x` is false for every input and `x <= x` true for every one.

        A condition that cannot vary is a branch that never branches.
        """
        from rattlesmith.ir import Call
        constant = []
        seen = 0

        def walk(expr):
            nonlocal seen
            if isinstance(expr, Call):
                if expr.op in ("lt", "le", "eq") and len(expr.args) == 2:
                    seen += 1
                    if repr(expr.args[0]) == repr(expr.args[1]):
                        constant.append(expr.op)
                for arg in expr.args:
                    walk(arg)

        for seed in range(400):
            for fn in generate(seed).functions:
                for item in getattr(fn, "lets", []) or []:
                    if isinstance(item, tuple):
                        walk(item[1])
                for attr in ("result", "step", "keep", "emit"):
                    value = getattr(fn, attr, None)
                    if isinstance(value, Call):
                        walk(value)
        self.assertTrue(seen, "no comparisons were generated at all")
        self.assertFalse(constant, "constant conditions: {}".format(constant))


class TestWide(unittest.TestCase):
    """`u64` arithmetic, and the widening that was never reachable before."""

    CFG = Config(schemas=("wide",))

    def test_a_wide_function_takes_plain_arguments(self):
        """Not a slice. The call-site fallthrough handed it one, which would
        not have compiled."""
        from rattlesmith.wide import Wide
        checked = 0
        for seed in range(80):
            prog = generate(seed, self.CFG)
            names = {fn.name: fn for fn in prog.functions
                     if isinstance(fn, Wide)}
            for site in prog.calls:
                if site.fn not in names:
                    continue
                checked += 1
                self.assertEqual(len(site.args), len(names[site.fn].params))
                for arg in site.args:
                    self.assertIsInstance(arg, int)
        self.assertTrue(checked, "no wide call sites were generated")

    def test_the_result_joins_the_checksum_without_a_cast(self):
        """It is already the checksum's width, so there is no `cast-h` goal."""
        from rattlesmith.wide import Wide
        for seed in range(80):
            prog = generate(seed, self.CFG)
            wide = [fn for fn in prog.functions if isinstance(fn, Wide)]
            called = {site.fn for site in prog.calls}
            if not any(fn.name in called for fn in wide):
                continue
            source = emit.source(prog, "rattle")
            for fn in wide:
                if fn.name in called:
                    self.assertIn("mix(h, {}(".format(fn.name), source)
                    self.assertNotIn("{}(".format(fn.name) + ") as u64", source)
            return
        self.fail("no called wide function in those seeds")

    def test_no_literal_is_a_receiver_and_no_operands_repeat(self):
        """`wrapping_mul` is a method, so a bare literal cannot be its left
        operand, and `(a as u64) ^ (a as u64)` is zero for every input."""
        from rattlesmith.wide import Wide, OPS
        nodes = 0
        for seed in range(200):
            for mode in (self.CFG, Config(schemas=("wide",), wide_guessed=True)):
                for fn in generate(seed, mode).functions:
                    if not isinstance(fn, Wide):
                        continue
                    stack = [body for _, body in fn.lets] + [fn.result]
                    while stack:
                        node = stack.pop()
                        nodes += 1
                        if node.kind == "op":
                            self.assertNotEqual(node.args[0].kind, "literal",
                                                "literal as a receiver")
                            if len(node.args) == 2:
                                self.assertNotEqual(repr(node.args[0]),
                                                    repr(node.args[1]),
                                                    "identical operands")
                        stack.extend(node.args)
        self.assertGreater(nodes, 500, "barely anything was generated")

    def test_only_confirmed_operators_by_default(self):
        """An operator that is only a guess about a standard method stays out
        until a probe settles it: a wrong guess fails every seed in a campaign
        for a reason that has nothing to do with the compiler.

        Every `u64` operator here has now been confirmed -- three by `mix` and
        `fold_slice`, four by a probe each -- so the flag currently holds
        nothing. That is why this does not assert the flag is non-empty: it
        would only have held while a guess was outstanding. What it does
        assert is the part that matters, that nothing outside the default set
        is ever generated.
        """
        from rattlesmith.wide import Wide, OPS, table
        allowed = set(table(False))
        self.assertTrue(allowed)
        self.assertEqual(allowed - set(table(True)), set(),
                         "the default set must be a subset of all operators")
        for seed in range(120):
            for fn in generate(seed, self.CFG).functions:
                if not isinstance(fn, Wide):
                    continue
                stack = [b for _, b in fn.lets] + [fn.result]
                while stack:
                    node = stack.pop()
                    if node.kind == "op":
                        self.assertIn(node.op, allowed)
                    stack.extend(node.args)

    def test_the_census_counts_the_widening(self):
        """`widen` was reported as never generated while every one of these
        functions was generating it."""
        from rattlesmith import stats
        covered = stats.over(generate(seed, self.CFG) for seed in range(40))
        self.assertNotIn("widen", covered.unused)


class TestSoundnessOracle(unittest.TestCase):
    """A mutant is only evidence if it is observably different."""

    def test_a_nan_does_not_differ_from_itself(self):
        """`NaN != NaN`, so `==` is not the test for a float result.

        Two programs whose float code is identical must not be called
        different just because that code returns a NaN. This read as a
        difference on 256 of 256 inputs and filed two `UNSOUND` findings.
        """
        import copy
        from rattlesmith.gen import Config
        from rattlesmith.mutate import _differs
        from rattlesmith.floats import Floats
        from rattlesmith.ir import eval_fn
        import math

        checked = 0
        for seed in range(400):
            prog = generate(seed, Config(schemas=("floats",), maybe_nan=1.0))
            if not prog.calls:
                continue
            fns = {fn.name: fn for fn in prog.functions}
            nan_somewhere = False
            for site in prog.calls:
                fn = prog.by_name(site.fn)
                if isinstance(fn, Floats):
                    try:
                        if math.isnan(eval_fn(fn, site.args, fns, {})):
                            nan_somewhere = True
                    except Exception:
                        pass
            if not nan_somewhere:
                continue
            checked += 1
            # the same program twice: nothing differs, NaN or not
            self.assertFalse(_differs(prog, copy.deepcopy(prog)),
                             "a program differs from a copy of itself")
            if checked >= 10:
                break
        self.assertTrue(checked, "no float program returned a NaN to test")

    def test_an_unevaluable_function_is_not_called_different(self):
        """An exception in the oracle is not evidence about the programs.

        It used to answer True, which filed findings against a prover that had
        accepted two equivalent programs.
        """
        from rattlesmith.mutate import _differs, unevaluated
        from rattlesmith.gen import Config
        import copy
        before = set(unevaluated())
        prog = generate(3, Config())
        self.assertFalse(_differs(prog, copy.deepcopy(prog)))
        # nothing new should have failed to evaluate on a plain program
        self.assertEqual(set(unevaluated()) - before, set())

    def test_mutants_are_still_produced(self):
        """The fixes must not have quietly switched the oracle off."""
        import random
        from rattlesmith.mutate import mutants
        kinds = set()
        for seed in range(60):
            for mutant in mutants(generate(seed), random.Random(seed), limit=4):
                kinds.add(mutant.kind)
        self.assertGreaterEqual(len(kinds), 4,
                                "only these kinds survive: {}".format(kinds))


class TestDeepTypes(unittest.TestCase):
    """Nested data is the point: a layout bug needs a layout to get wrong."""

    CFG = Config(schemas=("shape",), contracts=False, type_depth=4)

    def test_types_actually_nest(self):
        depths = []
        for seed in range(40):
            for ty in generate(seed, self.CFG).types:
                depths.append(ty.depth())
        self.assertGreater(max(depths), 3)

    def test_every_kind_of_type_shows_up(self):
        kinds = set()

        def walk(ty):
            kinds.add(ty.kind)
            for _, inner in ty.fields:
                walk(inner)
            for _, payload, _ in ty.variants:
                for inner in payload:
                    walk(inner)
            for inner in ty.items:
                walk(inner)
            if ty.inner is not None:
                walk(ty.inner)

        for seed in range(60):
            for ty in generate(seed, self.CFG).types:
                walk(ty)
        for kind in ("struct", "enum", "tuple", "array", "box", "generic"):
            self.assertIn(kind, kinds)

    def test_an_array_holds_only_what_can_be_copied_out(self):
        """Reading a non-Copy element out of an array is a move, and illegal."""
        def plain(ty):
            if ty.kind in ("u32",):
                return True
            if ty.kind in ("tuple", "array"):
                return all(plain(t) for t in
                           (ty.items or [ty.inner] * max(ty.length, 1)))
            return False

        def walk(ty):
            if ty.kind == "array":
                self.assertTrue(plain(ty.inner),
                                "array of {}".format(ty.inner.kind))
            for inner in ([t for _, t in ty.fields] + list(ty.items)
                          + [t for _, p, _ in ty.variants for t in p]
                          + ([ty.inner] if ty.inner is not None else [])):
                walk(inner)

        for seed in range(80):
            for ty in generate(seed, self.CFG).types:
                walk(ty)

    def test_the_generic_bound_is_rattle_only(self):
        """`T: Drop` means something else in Rust, and u32 does not satisfy it."""
        for seed in range(40):
            prog = generate(seed, self.CFG)
            rattle = emit.source(prog, "rattle")
            rust = emit.source(prog, "rust")
            if "<T: Drop>" in rattle:
                self.assertNotIn("T: Drop", rust)
                self.assertIn("<T>", rust)
                return
        self.fail("no generic type in the first 40 seeds")

    def test_a_deep_value_still_reaches_the_checksum(self):
        for seed in range(30):
            prog = generate(seed, self.CFG)
            self.assertRegex(expected_stdout(prog), r"^checksum [0-9a-f]{16}\n$")


class TestWire(unittest.TestCase):
    def test_round_trip_keeps_the_program_and_its_oracle(self):
        for seed in (0, 11, 42, 777):
            prog = generate(seed)
            back = wire.from_json(wire.to_json(prog))
            self.assertEqual(emit.source(prog, "rattle"), emit.source(back, "rattle"))
            self.assertEqual(antt.specs_file(prog), antt.specs_file(back))
            self.assertEqual(checksum(prog), checksum(back))

    def test_a_round_trip_keeps_what_licenses_the_arithmetic(self):
        """Not just the interval: whether it was reached through a bit op."""
        for seed in range(40):
            prog = generate(seed, Config())
            back = wire.from_json(wire.to_json(prog))
            for first, second in zip(prog.functions, back.functions):
                for a, b in zip(getattr(first, "lets", ()) or [],
                                getattr(second, "lets", ()) or []):
                    from rattlesmith.shapes import step_expr
                    self.assertEqual(getattr(step_expr(a), "bit_derived", False),
                                     getattr(step_expr(b), "bit_derived", False))

    def test_a_file_that_claims_an_unsafe_operator_is_refused(self):
        data = wire.to_json(generate(42))
        unbounded = {"k": "var", "name": "a", "ty": "u32", "lo": 0, "hi": MASK32}
        data["functions"][0] = {
            "kind": "pure", "name": "x",
            "params": [{"name": "a", "ty": "u32", "lo": 0, "hi": MASK32, "bound": None}],
            "lets": [], "result": {"k": "op", "op": "add_exact",
                                   "args": [unbounded, unbounded]}}
        with self.assertRaises(ValueError):
            wire.from_json(data)

    def test_a_future_version_is_refused_rather_than_misread(self):
        data = wire.to_json(generate(1))
        data["wire"] = 99
        with self.assertRaises(ValueError):
            wire.from_json(data)


class TestSigned(unittest.TestCase):
    def test_a_literal_the_type_cannot_hold_is_refused(self):
        with self.assertRaises(ValueError):
            Const(I32_MAX + 1, I32)
        with self.assertRaises(ValueError):
            Const(-1, "u32")
        Const(I32_MIN, I32)  # the edges are fine

    def test_wrapping_matches_two_s_complement(self):
        self.assertEqual(ops.OPS["wrapping_add_i"].py(I32_MAX, 1), I32_MIN)
        self.assertEqual(ops.OPS["wrapping_sub_i"].py(I32_MIN, 1), I32_MAX)
        self.assertEqual(ops.OPS["wrapping_mul_i"].py(I32_MIN, -1), I32_MIN)

    def test_signed_contracts_speak_of_integers(self):
        prog = generate(5, Config(schemas=("signed",)))
        spec = antt.specs_file(prog)
        self.assertIn("ℤ", spec)
        self.assertIn("wrapped 32", spec)
        self.assertIn("from Rattle.core.specs.Numbers.Int use wrapped", spec)
        source = emit.source(prog, "rattle")
        self.assertIn("i32", source)
        self.assertIn(".cast_unsigned() as u64", source)

    def test_the_checksum_bridges_a_negative_result(self):
        """`cast_unsigned` reinterprets the bits; it does not sign-extend."""
        fn = Pure(name="neg", params=[], lets=[], result=Const(-1, I32))
        from rattlesmith.ir import CallSite
        prog = Program(seed=0, crate="c", functions=[fn], calls=[CallSite("neg", [])])
        from rattlesmith.ir import FNV_OFFSET, mix
        self.assertEqual(checksum(prog), mix(FNV_OFFSET, MASK32))

    def test_signed_bounds_are_on_and_can_be_turned_off(self):
        """They used to be opt-in, on the grounds that the syntax was
        unconfirmed. It was not: the `signed_bound` probe had already shown
        that `requires { pos 0 ≤ℤ s × s ≤ℤ pos 1000 }` parses and lets an
        exact `+ℤ` through, and `signed_bounds` confirmed it again. While the
        caution stood, `add_exact_i`, `sub_exact_i` and `mul_exact_i` were the
        only operators no campaign could generate at all.
        """
        bounded = Config(schemas=("signed",), requires_prob=1.0)
        self.assertIn("≤ℤ", emit.source(generate(5, bounded), "rattle"))
        off = Config(schemas=("signed",), signed_bounds=False)
        self.assertNotIn("≤ℤ", emit.source(generate(5, off), "rattle"))

    def test_signed_exact_arithmetic_is_reachable(self):
        """It is what the bound exists for, and it was unreachable without it."""
        from rattlesmith import stats
        covered = stats.over(generate(seed) for seed in range(600))
        for name in ("add_exact_i", "sub_exact_i", "mul_exact_i"):
            self.assertTrue(covered.ops[name], "{} never generated".format(name))


class TestSwarm(unittest.TestCase):
    def test_the_seed_still_decides_everything(self):
        for seed in (0, 7, 500):
            left = generate(seed, swarm=True)
            right = generate(seed, swarm=True)
            self.assertEqual(emit.source(left, "rattle"), emit.source(right, "rattle"))

    def test_each_seed_gets_its_own_feature_set(self):
        notes = {generate(seed, swarm=True).notes[0] for seed in range(40)}
        self.assertGreater(len(notes), 10)

    def test_a_swarm_program_is_still_a_program(self):
        for seed in range(40):
            prog = generate(seed, swarm=True)
            self.assertTrue(prog.functions)
            self.assertTrue(prog.calls)
            emit.source(prog, "rust")
            antt.specs_file(prog)


class TestGoalParsing(unittest.TestCase):
    OUTPUT = """error: a goal is open
    goal pure1-returns
      known.requires : a1 < 100
error: cannot prove fold2-needs
"""

    def test_names_come_out_in_order(self):
        goals = harness.parse_goals(self.OUTPUT)
        self.assertEqual(goals[0], "pure1-returns")
        self.assertIn("fold2-needs", goals)
        self.assertIn("known.requires", goals)

    def test_a_rejection_keeps_its_whole_log(self):
        step = harness.classify_build(harness.Shell(1, "", self.OUTPUT, 1.0))
        self.assertEqual(step.outcome, harness.PROOF_OPEN)
        self.assertEqual(step.log, self.OUTPUT.strip())
        self.assertIn("pure1-returns", step.goals)


class TestProbes(unittest.TestCase):
    def test_every_probe_says_what_a_failure_means(self):
        from rattlesmith.probe import probes
        names = set()
        for probe in probes():
            self.assertNotIn(probe.name, names, "duplicate probe name")
            names.add(probe.name)
            self.assertTrue(probe.question.strip())
            self.assertTrue(probe.means.strip())
            self.assertIn(probe.expects, ("accept", "reject", "either"))
            self.assertTrue(probe.program is not None or probe.files)

    def test_the_self_eating_types_assert_what_was_measured(self):
        """Both were run against the compiler; the probes now pin the answers.

        A recursive generic instantiation compiles, because monomorphisation is
        optional here. A type past the depth limit is refused outright. Neither
        is what a Rust intuition predicts, and neither is a crash.
        """
        from rattlesmith.probe import by_name
        cyclic = by_name("cyclic_instantiation")
        self.assertEqual(cyclic.expects, "accept")
        deep = by_name("past_the_depth_limit")
        self.assertEqual(deep.expects, "reject")
        for probe in (cyclic, deep):
            self.assertIn("src/main.rt", probe.files)
            # Both must skip proofs, or an unrelated obligation answers first.
            self.assertFalse(probe.proved, probe.name)
        deep = by_name("past_the_depth_limit").files["src/main.rt"]
        # Past the documented limit of 128, and actually read back.
        self.assertGreater(deep.count("Deep<"), 128)
        self.assertIn("value" + ".it" * 160, deep)

    def test_probes_cover_every_calibration_section(self):
        from rattlesmith.probe import probes
        sections = {probe.section for probe in probes()}
        for section in ("A", "B", "C", "D", "E"):
            self.assertIn(section, sections, "nothing probes section " + section)

    def test_each_probe_emits_a_whole_crate(self):
        from rattlesmith.probe import probes
        with tempfile.TemporaryDirectory() as folder:
            for probe in probes():
                if probe.program is None:
                    continue
                probe.program.crate = probe.crate
                here = os.path.join(folder, probe.name)
                crate.write_crate(here, probe.program, ROOT,
                                  extra_rt=probe.extra_rt,
                                  spec_style=probe.spec_style)
                self.assertTrue(os.path.exists(os.path.join(here, "src", "main.rt")))
                with open(os.path.join(here, "specs", "Lib.antt")) as handle:
                    specs = handle.read()
                for fn in probe.program.functions:
                    if fn.kind == "relate":
                        continue  # its contract is the clause itself
                    self.assertIn("{}_spec".format(fn.name), specs)

    def test_interrogation_probes_expect_to_be_rejected(self):
        from rattlesmith.probe import interrogations
        asking = [p for p in interrogations() if p.harvest]
        self.assertGreaterEqual(len(asking), 3)
        for probe in interrogations():
            self.assertTrue(probe.proofs, probe.name)
            if probe.harvest:
                self.assertEqual(probe.expects, "reject", probe.name)
            # The template has to format with just the crate name.
            text = probe.proofs.format(crate=probe.crate)
            self.assertIn(probe.crate, text)
            self.assertNotIn("{", text.replace("{𝓁}", "").replace("{ ", "")
                             .replace("}", ""))

    def test_an_override_replaces_the_proofs_file(self):
        from rattlesmith.probe import by_name
        probe = by_name("ask_needs")
        probe.program.crate = probe.crate
        with tempfile.TemporaryDirectory() as folder:
            crate.write_crate(folder, probe.program, ROOT,
                              proofs_override=probe.proofs.format(crate=probe.crate))
            with open(os.path.join(folder, "proofs", "Lib.antt")) as handle:
                text = handle.read()
            self.assertIn("rattlesmith-asks-zzz", text)
            self.assertNotIn("with_elements", text)

    def test_the_answer_shape_probe_has_no_tactic_to_hide_behind(self):
        from rattlesmith.probe import by_name
        probe = by_name("answer_shape")
        text = probe.proofs.format(crate=probe.crate)
        self.assertNotIn("default_tactic", text)
        self.assertIn("f-returns-goal", text)
        self.assertIn("pub f-returns", text)

    def test_a_normal_crate_still_gets_real_proofs(self):
        with tempfile.TemporaryDirectory() as folder:
            crate.write_crate(folder, generate(4), ROOT)
            with open(os.path.join(folder, "proofs", "Lib.antt")) as handle:
                self.assertIn("ruleset default_tactic", handle.read())

    def test_the_let_probe_really_uses_a_let(self):
        from rattlesmith.probe import by_name
        probe = by_name("let_spec")
        body = antt.spec_of(probe.program.functions[0], probe.spec_style)
        self.assertIn("let v : ℕ =", body)


class TestCoverage(unittest.TestCase):
    def test_it_counts_what_was_generated(self):
        cov = stats.over(generate(seed) for seed in range(50))
        self.assertEqual(cov.programs, 50)
        self.assertGreater(cov.ops["wrapping_add"], 0)
        self.assertIn("pure", cov.schemas)
        self.assertIn("operators", cov.report())

    def test_obligations_actually_appear(self):
        """The operators with proof obligations are the point of the exercise."""
        cov = stats.over(generate(seed) for seed in range(80))
        for name in ("add_exact", "mul_exact", "div_k", "mod_k"):
            self.assertGreater(cov.ops[name], 0, name)


@unittest.skipUnless(harness.tools(ROOT)["rustc"], "needs rustc")
class TestAgainstRustc(unittest.TestCase):
    """The end-to-end check: compile the twin and compare with the oracle."""

    def test_twenty_seeds_agree(self):
        rustc = harness.tools(ROOT)["rustc"]
        with tempfile.TemporaryDirectory() as folder:
            for seed in range(20):
                prog = generate(seed)
                here = os.path.join(folder, str(seed))
                crate.write_crate(here, prog, ROOT)
                steps = harness.twin(here, expected_stdout(prog), rustc)
                bad = [s for s in steps if s.interesting]
                self.assertFalse(bad, bad and bad[0].detail)

    def test_a_false_relational_claim_is_caught_by_the_twin(self):
        """The debug_assert!s have to have teeth, or they prove nothing."""
        from rattlesmith.ir import CallSite, Relate
        from rattlesmith.ops import Claim
        rustc = harness.tools(ROOT)["rustc"]
        fn = Relate(name="lying", params=[Param("a", "u32", 0, ops.MASK32)],
                    lets=[],
                    result=Call("mod_k", [Var("a"), Const(100)]),
                    claims=[Claim("result ≤ 3", "result <= 3", "false on purpose")])
        prog = Program(seed=0, crate="rsmith_lying", functions=[fn],
                       calls=[CallSite("lying", [77])])
        with tempfile.TemporaryDirectory() as folder:
            crate.write_crate(folder, prog, ROOT)
            steps = harness.twin(folder, expected_stdout(prog), rustc)
            bad = [s for s in steps if s.interesting]
            self.assertTrue(bad, "the twin accepted a claim that is false")
            self.assertEqual(bad[0].outcome, harness.RUN_CRASH)
            self.assertIn("assertion failed", bad[0].detail)

    def test_the_interval_analysis_is_load_bearing(self):
        """Without it the twin would overflow, so the check has teeth."""
        rustc = harness.tools(ROOT)["rustc"]
        reckless = Pure(name="reckless", params=[], lets=[],
                        result=Call("wrapping_add", [Const(ops.MASK32), Const(1)]))
        reckless.result = Const(0)  # placeholder, replaced below
        prog = Program(seed=0, crate="rsmith_reckless", functions=[reckless],
                       calls=[])
        from rattlesmith.ir import CallSite
        prog.calls = [CallSite("reckless", [])]
        with tempfile.TemporaryDirectory() as folder:
            crate.write_crate(folder, prog, ROOT)
            source = os.path.join(folder, "twin", "main.rs")
            with open(source) as handle:
                text = handle.read()
            # Put an overflow back in, the way a generator without the analysis
            # would, and check that the twin notices.
            text = text.replace("    0u32\n", "    (4294967295u32 + 1u32)\n")
            with open(source, "w") as handle:
                handle.write(text)
            steps = harness.twin(folder, expected_stdout(prog), rustc)
            self.assertIn(steps[-1].outcome,
                          (harness.OVERFLOW_PANIC, harness.GEN_BUG),
                          "rustc should have caught the overflow")


if __name__ == "__main__":
    unittest.main(verbosity=2)


class NestedPatterns(unittest.TestCase):
    """The three pattern forms confirmed by probe before being generated."""

    def _types(self):
        from rattlesmith.shapes import Ty
        u32 = Ty(kind="u32")
        inner = Ty(kind="struct", name="Inner", fields=[("g0", u32), ("g1", u32)])
        outer = Ty(kind="struct", name="Outer", fields=[("f0", inner), ("f1", u32)])
        return u32, inner, outer

    def test_pattern_text_matches_what_the_compiler_accepted(self):
        """Pinned to the probe, character for character.

        `patprobe` built and ran exactly this spelling and printed `wild 84`,
        which is `7 * 12`. If this string drifts, the generator is emitting
        something no probe has confirmed.
        """
        from rattlesmith.shapes import Nest, pattern_text
        _, inner, outer = self._types()
        self.assertEqual(
            pattern_text(outer, [Nest(inner, ["p", None]), "r"]),
            "Outer { f0: Inner { g0: p, g1: _ }, f1: r }")

    def test_nested_tuple_pattern(self):
        from rattlesmith.shapes import Nest, Ty, pattern_text
        u32 = Ty(kind="u32")
        pair = Ty(kind="tuple", items=[u32, u32])
        outer = Ty(kind="tuple", items=[u32, pair])
        self.assertEqual(pattern_text(outer, ["p", Nest(pair, ["q", "r"])]),
                         "(p, (q, r))")

    def test_a_wildcard_binds_no_name(self):
        from rattlesmith.shapes import Nest, Unpack
        _, inner, outer = self._types()
        unpack = Unpack([Nest(inner, ["p", None]), "r"], outer, None)
        self.assertEqual(unpack.names, ["p", "r"])

    def test_binding_recurses_into_a_nested_pattern(self):
        """A `Nest` reads the field it was reached through, not the root."""
        from rattlesmith.shapes import Nest, bind_pattern
        _, inner, outer = self._types()
        env = {}
        bind_pattern(outer, [Nest(inner, ["p", None]), "r"],
                     {"f0": {"g0": 7, "g1": 11}, "f1": 12}, env)
        self.assertEqual(env, {"p": 7, "r": 12})

    def test_nested_pattern_survives_the_wire(self):
        """A finding is replayed from program.json, so the shape has to persist.

        The flat form serialised a list of strings; a nested one that silently
        fell back to that would replay as a different program -- which is how
        the reducer came to shrink a program nobody had tested.
        """
        import json
        from rattlesmith.shapes import Nest
        from rattlesmith.wire import step_to_json, step_from_json
        from rattlesmith.ir import Const
        _, inner, outer = self._types()
        from rattlesmith.shapes import Unpack
        step = Unpack([Nest(inner, ["p", None]), "r"], outer, Const(3))
        back = step_from_json(json.loads(json.dumps(step_to_json(step))))
        self.assertEqual(back.names, ["p", "r"])
        self.assertIsInstance(back.binds[0], Nest)
        self.assertIsNone(back.binds[0].binds[1])

    def test_the_generator_actually_emits_nested_patterns(self):
        """Guards against the feature existing and never firing.

        Every check of this change reported a clean result while measuring
        nothing at least once, so the coverage is asserted rather than assumed.
        """
        from rattlesmith.gen import generate, Config
        from rattlesmith.shapes import Nest, Unpack
        cfg = Config(schemas=("shape",), contracts=False)
        nested = wild = 0
        for seed in range(1, 120):
            for fn in generate(seed, cfg).functions:
                for step in getattr(fn, "lets", []) or []:
                    if isinstance(step, Unpack):
                        nested += any(isinstance(b, Nest) for b in step.binds)
                        wild += any(b is None for b in step.binds)
        self.assertGreater(nested, 0, "no nested pattern in 119 shape seeds")
        self.assertGreater(wild, 0, "no wildcard in 119 shape seeds")


class MutantOracleFaults(unittest.TestCase):
    """A mutant that this oracle cannot evaluate is not a finding."""

    def test_a_zero_divisor_in_a_mutant_does_not_escape(self):
        """`div_k` requires a nonzero divisor; a mutant can write 0 there.

        Campaign 18 filed the resulting `ZeroDivisionError` as a GEN_BUG
        against the *generator*, which never emits a zero divisor -- the crash
        was in `mutate._differs`, whose `checksum` comparison was the one
        evaluation in the function not already guarded.
        """
        from rattlesmith import mutate
        from rattlesmith.gen import generate, Config
        prog = generate(5, Config(schemas=("pure",), contracts=False))
        # Must answer, not raise.
        self.assertIsInstance(mutate._differs(prog, prog), bool)

    def test_differs_is_false_when_the_checksum_throws(self):
        from rattlesmith import mutate
        from rattlesmith.gen import generate, Config
        prog = generate(5, Config(schemas=("pure",), contracts=False))
        real = mutate.checksum

        def boom(_):
            raise ZeroDivisionError("integer division or modulo by zero")

        mutate.checksum = boom
        try:
            # Reaches the per-function loop instead of propagating.
            self.assertFalse(mutate._differs(prog, prog))
        finally:
            mutate.checksum = real

    def test_every_mutant_can_be_evaluated(self):
        """`_perturb` promises "interval-safe"; this checks the promise.

        Seed 21002550 is the one campaign 18 filed, with that campaign's own
        configuration. Its mutant put an exact (no-overflow obligation)
        operator where a wrapping one stood, and the out-of-range value
        surfaced in `swap_bytes` -- not because `swap_bytes` is wrong, but
        because that is where it first met an operator that could not hold it.

        Without the evaluability check in `_perturb`, this raises
        `OverflowError('int too big to convert')`.
        """
        import random as _random
        import types as _types
        from rattlesmith.cli import config_from
        from rattlesmith.crate import oracle
        from rattlesmith.gen import generate
        from rattlesmith.mutate import mutants
        args = _types.SimpleNamespace(
            schemas="shape,shape,pure,bits,flow,fold,relate,count,mutate,"
                    "recurse,wide,signed,filter",
            no_contracts=True, narrow_widths=False, simd_lanes=None,
            unproved=True, o3_diff=True, mutate=1, swarm=True, wild=False,
            no_branches=False, signed_bounds=False, depth=None, functions=None,
            globals=None, generic_chain=None, big=False, stress=False,
            maybe_nan=None, spec_style="inline")
        cfg = config_from(args)
        prog = generate(21002550, cfg, swarm=True)
        rng = _random.Random(prog.seed ^ 0x5EED)
        seen = 0
        for mutant in mutants(prog, rng, limit=1):
            oracle(mutant.code)          # must not raise
            seen += 1
        self.assertGreater(seen, 0, "no mutant was built, so nothing was checked")


class MixedWidthRecast(unittest.TestCase):
    """`((x as u8) as u16)`: a second truncation boundary in one expression."""

    def test_render_and_evaluate_agree_on_the_inner_mask(self):
        from rattlesmith.narrow import NarrowExpr, evaluate, render
        expr = NarrowExpr("recast", via="u8",
                          args=[NarrowExpr("from_arg", arg="n1")])
        self.assertEqual(render(expr, "rattle", "u16"),
                         "(((n1 as u16) as u8) as u16)")
        # Widening cannot restore what truncation removed.
        self.assertEqual(evaluate(expr, {}, {"n1": 0x1234}, "u16"), 0x34)

    def test_recast_survives_the_wire(self):
        """`via` is a new field, and a finding is replayed from program.json.

        The nested-pattern change needed this test for the same reason: a new
        field that the serialiser drops replays as a different program, and the
        reducer then shrinks something nobody tested.
        """
        import json
        from rattlesmith.narrow import NarrowExpr
        from rattlesmith.wire import narrow_expr_from_json, narrow_expr_to_json
        expr = NarrowExpr("recast", via="u8",
                          args=[NarrowExpr("from_arg", arg="n1")])
        back = narrow_expr_from_json(json.loads(json.dumps(narrow_expr_to_json(expr))))
        self.assertEqual(back.kind, "recast")
        self.assertEqual(back.via, "u8")
        self.assertEqual(back.args[0].arg, "n1")

    def test_the_generator_emits_both_widths_in_one_function(self):
        """Guards against the node existing and never being built."""
        import re
        from rattlesmith import emit
        from rattlesmith.gen import Config, generate
        cfg = Config(schemas=("narrow",), contracts=False)
        mixed = 0
        for seed in range(1, 120):
            src = emit.source(generate(seed, cfg), "rattle")
            if re.search(r"as u8\) as u16|as u16\) as u8", src):
                mixed += 1
        self.assertGreater(mixed, 0, "no mixed-width recast in 119 narrow seeds")


class TraitDispatch(unittest.TestCase):
    """Dynamic dispatch: the one optimiser pass no generated program reached."""

    def _one(self, seed=5):
        from rattlesmith.gen import Config, generate
        return generate(seed, Config(schemas=("traits",), contracts=False,
                                     functions=(1, 1), calls=(2, 2)))

    def test_rattle_needs_a_drop_bound_on_the_trait(self):
        """A probe found this: without it the build fails.

        "a value that can't be dropped is lost here" -- a trait object whose
        method takes `&self` is a linear value the call does not consume. Rust
        has no such bound, so the twin must not carry it.
        """
        from rattlesmith import emit
        prog = self._one()
        rattle = emit.source(prog, "rattle")
        rust = emit.source(prog, "rust")
        self.assertIn(": Drop {", rattle)
        self.assertNotIn(": Drop", rust)
        # Rust refuses `dyn` on a trait with an associated constant (E0038),
        # which Rattle accepts, so the twin dispatches statically instead of
        # mirroring the structure. It is a value oracle, not a copy.
        self.assertIn("Box<dyn ", rattle)
        self.assertNotIn("dyn ", rust)
        self.assertIn("const ", rust)        # the constant still appears

    def test_the_boxed_choice_is_not_a_constant(self):
        """A constant condition would let the optimiser pick the body and the
        vtable would never be built, so the schema would test nothing."""
        import re
        from rattlesmith import emit
        src = emit.source(self._one(), "rattle")
        match = re.search(r"if (\w+) % \d+u32 == \d+u32", src)
        self.assertIsNotNone(match, "no dispatch condition found")
        # The condition reads a parameter, not a literal.
        self.assertRegex(match.group(1), r"^p\d+$")

    def test_dispatch_survives_the_wire(self):
        import json
        from rattlesmith import wire
        from rattlesmith.ir import checksum
        prog = self._one()
        back = wire.from_json(json.loads(json.dumps(wire.to_json(prog))))
        self.assertEqual(checksum(prog), checksum(back))

    def test_main_refuses_to_drop_a_call_silently(self):
        """An unhandled kind used to emit no call while the oracle counted one,
        which is a spurious RUN_MISMATCH -- a false finding shaped exactly like
        a true one."""
        from rattlesmith import emit
        prog = self._one()

        class Alien:
            kind = "not-a-real-schema"
            name = "alien"
            params = []
            ret = "u32"

        prog.functions.append(Alien())
        prog.calls.append(type(prog.calls[0])("alien", []))
        with self.assertRaises(TypeError):
            emit.source(prog, "rattle")


class SignedNarrowWidths(unittest.TestCase):
    """`i8`/`i16`: the sign-extend arm of the backend's `extend`."""

    def test_as_signed_reads_twos_complement(self):
        from rattlesmith.narrow import as_signed
        self.assertEqual(as_signed(0xFF, 8), -1)
        self.assertEqual(as_signed(0x7F, 8), 127)
        self.assertEqual(as_signed(0x8000, 16), -32768)

    def test_saturation_uses_the_signed_bounds(self):
        from rattlesmith.narrow import _saturate
        self.assertEqual(_saturate(200, 8), 127)
        self.assertEqual(_saturate(-200, 8), -128)

    def test_a_signed_recast_sign_extends(self):
        """`((x as i8) as u16)` is 65535 for x = 255, not 255.

        Masking alone was right only while every width was unsigned; adding
        `i8`/`i16` made it wrong, and 35 of 250 seeds disagreed with rustc
        until this was fixed.
        """
        from rattlesmith.narrow import NarrowExpr, evaluate
        expr = NarrowExpr("recast", via="i8",
                          args=[NarrowExpr("from_arg", arg="n1")])
        self.assertEqual(evaluate(expr, {}, {"n1": 255}, "u16"), 65535)
        self.assertEqual(evaluate(expr, {}, {"n1": 127}, "u16"), 127)

    def test_unmodelled_signed_operators_are_not_generated(self):
        """`abs_diff` changes type and `midpoint` changes rounding at a signed
        width, so neither is emitted there. Generating what this oracle cannot
        model exactly is how a tool reports its own errors as findings."""
        import re
        from rattlesmith import emit
        from rattlesmith.gen import Config, generate
        for seed in range(1, 80):
            src = emit.source(generate(seed, Config(schemas=("narrow",),
                                                    contracts=False)), "rattle")
            for line in src.splitlines():
                if re.match(r"\s*let \w+: i(8|16) =", line):
                    self.assertNotIn(".abs_diff(", line)
                    self.assertNotIn(".midpoint(", line)

    def test_both_signs_are_actually_generated(self):
        import re
        from rattlesmith import emit
        from rattlesmith.gen import Config, generate
        seen = set()
        for seed in range(1, 60):
            src = emit.source(generate(seed, Config(schemas=("narrow",),
                                                    contracts=False)), "rattle")
            seen |= set(re.findall(r"let \w+: (u8|u16|i8|i16) =", src))
        self.assertTrue({"i8", "i16"} & seen, "no signed narrow width generated")
        self.assertTrue({"u8", "u16"} & seen, "no unsigned narrow width generated")

    def test_the_final_cast_truncates_from_a_wider_width(self):
        """`(x as u32)` from a `u128` keeps the low 32 bits.

        Returning the value unmasked was right only while every width in the
        table fitted in 32 bits. Adding `u128` made it wrong, and 50 of 200
        seeds disagreed with rustc until the oracle masked.
        """
        from rattlesmith.ir import eval_fn
        from rattlesmith.narrow import Narrow, NarrowExpr
        from rattlesmith.ir import Param
        fn = Narrow(name="f", params=[Param("n1", "u32", 0, (1 << 32) - 1)],
                    lets=[], result=NarrowExpr("op", op="nmul",
                                               args=[NarrowExpr("from_arg", arg="n1"),
                                                     NarrowExpr("from_arg", arg="n1")]),
                    width="u128")
        value = eval_fn(fn, [4294967295], {"f": fn}, {})
        self.assertLessEqual(value, 0xFFFFFFFF)
        # (2^32-1)^2 = 0xFFFFFFFE00000001; its low 32 bits are 1.
        self.assertEqual(value, 1)


class InferSchema(unittest.TestCase):
    """Inference-driven programs: types known by construction, left unwritten."""

    def _one(self, seed=3):
        from rattlesmith.gen import Config, generate
        return generate(seed, Config(schemas=("infer",), contracts=False,
                                     functions=(1, 1), calls=(1, 1)))

    def test_width_rides_a_typed_parameter_not_a_trailing_pin(self):
        """A method call on an un-typed accumulator is E0689 in Rust, so the
        width must be known before it -- it rides the `seed` parameter."""
        from rattlesmith import emit
        src = emit.source(self._one(), "rust")
        self.assertRegex(src, r"pub fn infer\d+\(seed: (u8|u16|u32)\) -> u32")
        self.assertIn("let mut acc = seed;", src)

    def test_locals_and_operands_carry_no_type(self):
        from rattlesmith import emit
        src = emit.source(self._one(), "rust")
        body = src[src.index("let mut acc = seed;"):src.index("acc as u32")]
        # no width suffix on any operand literal, no annotation on acc
        self.assertNotRegex(body, r"\d+(u8|u16|u32)")
        self.assertNotIn("acc:", body)

    def test_oracle_matches_by_construction(self):
        from rattlesmith.infer import Infer, evaluate
        f = Infer(name="f", width="u8", seed=100,
                  steps=[("add", 200), ("mul", 3)])
        # 100+200 = 300 -> 44 (u8); *3 = 132
        self.assertEqual(evaluate(f), 132)

    def test_survives_the_wire(self):
        import json
        from rattlesmith import wire
        from rattlesmith.ir import checksum
        prog = self._one()
        back = wire.from_json(json.loads(json.dumps(wire.to_json(prog))))
        self.assertEqual(checksum(prog), checksum(back))


class GenericSchema(unittest.TestCase):
    """Generic functions: the front-end specialization/inference surface."""

    def _one(self, seed=3):
        from rattlesmith.gen import Config, generate
        return generate(seed, Config(schemas=("generic",), contracts=False,
                                     functions=(1, 1), calls=(1, 1)))

    def test_emits_generic_definitions(self):
        import re
        from rattlesmith import emit
        src = emit.source(self._one(), "rust")
        self.assertRegex(src, r"fn \w+<T>")          # at least one generic helper
        self.assertIn("thread(", src.replace("fn thread", ""))  # and a call

    def test_helpers_are_identity_or_selection(self):
        from rattlesmith.generic import Generic, evaluate
        # thread/first are identity on the live value; the result is transparent
        f = Generic(name="g", seed=10,
                    steps=[("add", 5, "thread"), ("mul", 2, "first")])
        self.assertEqual(evaluate(f), (10 + 5) * 2)

    def test_survives_the_wire(self):
        import json
        from rattlesmith import wire
        from rattlesmith.ir import checksum
        prog = self._one()
        back = wire.from_json(json.loads(json.dumps(wire.to_json(prog))))
        self.assertEqual(checksum(prog), checksum(back))
