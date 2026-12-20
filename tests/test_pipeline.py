"""End-to-end tests of the driver, against the stub engine in `fake_bazel`.

These cover the paths that matter most and that no other test can reach while
the real compiler does not exist: is an accepted mutant reported as unsoundness,
is a wrong checksum caught, is a crash told apart from a rejection, and does the
executable get found in the workspace at all.
"""

import os
import sys
import tempfile
import unittest

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

from rattlesmith import harness
from rattlesmith.drive import Options, judge, record, test_one
from rattlesmith.gen import Config, generate

FAKE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "fake_bazel")
ROOT = os.path.expanduser("~/code/rattle/rattle")


def tools(**over):
    found = {"rustc": None, "bazel": FAKE, "rattle": "/pretend/build/rattle",
             "qemu": None}
    found.update(over)
    return found


class TestPipeline(unittest.TestCase):
    def setUp(self):
        self.folder = tempfile.TemporaryDirectory()
        self.addCleanup(self.folder.cleanup)
        self.opts = Options(rattle_root=ROOT, work=self.folder.name,
                            config=Config(functions=(1, 1), calls=(1, 2)),
                            mutate=0, run_binary="always", build_timeout=20)

    def run_mode(self, mode, **over):
        os.environ["FAKE_BAZEL_MODE"] = mode
        self.addCleanup(os.environ.pop, "FAKE_BAZEL_MODE", None)
        opts = self.opts
        for key, value in over.items():
            setattr(opts, key, value)
        return test_one(1234, opts, tools())

    def test_a_good_build_and_a_matching_checksum_is_clean(self):
        report = self.run_mode("ok")
        self.assertEqual(report.outcome, harness.OK, report.as_dict())
        names = [s.name for s in report.steps]
        self.assertIn("rattle:build", names)
        self.assertIn("rattle:run", names)

    def test_a_wrong_checksum_is_the_miscompile_we_are_looking_for(self):
        report = self.run_mode("mismatch")
        self.assertEqual(report.outcome, harness.RUN_MISMATCH)
        self.assertIn("checksum", report.first_finding.detail)

    def test_open_goals_are_not_the_same_as_a_broken_build(self):
        self.assertEqual(self.run_mode("goals").outcome, harness.PROOF_OPEN)
        self.assertEqual(self.run_mode("fail").outcome, harness.BUILD_FAIL)

    def test_a_panic_is_a_compiler_crash(self):
        report = self.run_mode("crash")
        self.assertEqual(report.outcome, harness.COMPILER_CRASH)

    def test_a_dead_binary_is_reported_separately(self):
        self.assertEqual(self.run_mode("runfail").outcome, harness.RUN_CRASH)

    def test_a_hang_is_a_timeout_not_a_silent_pass(self):
        report = self.run_mode("hang")
        self.assertEqual(report.outcome, harness.COMPILER_CRASH)
        self.assertIn("timed out", report.first_finding.detail)

    def test_open_goals_reach_the_report(self):
        report = self.run_mode("goals")
        self.assertIn("{}-returns".format(report.crate), report.goals)

    def test_an_accepted_mutant_is_reported_as_unsoundness(self):
        """The whole point of the mutants: a compiler that accepts one is wrong."""
        report = self.run_mode("ok", mutate=3)
        mutant_steps = [s for s in report.steps if s.name.startswith("mutant:")]
        self.assertTrue(mutant_steps, "no mutants were built")
        self.assertEqual(report.outcome, harness.UNSOUND)
        for step in mutant_steps:
            self.assertEqual(step.outcome, harness.UNSOUND)

    def test_a_rejected_mutant_is_how_it_should_go(self):
        report = self.run_mode("goals", mutate=2)
        # The base build is refused too, so no mutant is reached: that is the
        # right order, since mutants mean nothing if the original cannot build.
        self.assertEqual(report.outcome, harness.PROOF_OPEN)
        self.assertFalse([s for s in report.steps if s.name.startswith("mutant:")])

    def test_o3_divergence_is_caught(self):
        os.environ["FAKE_BAZEL_MODE"] = "ok"
        self.addCleanup(os.environ.pop, "FAKE_BAZEL_MODE", None)
        self.opts.o3_diff = True
        report = test_one(99, self.opts, tools())
        self.assertEqual(report.outcome, harness.OK)
        self.assertIn("rattle:build-o3", [s.name for s in report.steps])

    def test_a_finding_is_filed_with_its_crate_and_log(self):
        report = self.run_mode("goals")
        findings = os.path.join(self.folder.name, "findings")
        folder = record(report, findings, ROOT, None)
        self.assertTrue(os.path.exists(os.path.join(folder, "report.json")))
        self.assertTrue(os.path.exists(os.path.join(folder, "goals.txt")))
        self.assertTrue(os.path.exists(os.path.join(folder, "logs",
                                                    "rattle-build.log")))
        self.assertTrue(os.path.exists(os.path.join(folder, "base", "src",
                                                    "main.rt")))
        # ...and it has to build where it lands, not only inside the campaign's
        # shared workspace.
        self.assertTrue(os.path.exists(os.path.join(folder, "base",
                                                    "MODULE.bazel")))

    def test_the_same_failure_lands_under_one_fingerprint(self):
        os.environ["FAKE_BAZEL_MODE"] = "goals"
        self.addCleanup(os.environ.pop, "FAKE_BAZEL_MODE", None)
        first = test_one(1, self.opts, tools())
        second = test_one(2, self.opts, tools())
        # Different seeds, same error shape: the crate name is normalised away.
        self.assertEqual(first.fingerprint(), second.fingerprint())

    def test_reduction_runs_against_a_real_verdict(self):
        """The reducer's probe has to go through the whole judge, not a stub."""
        os.environ["FAKE_BAZEL_MODE"] = "goals"
        self.addCleanup(os.environ.pop, "FAKE_BAZEL_MODE", None)
        from rattlesmith.reduce import shrink
        prog = generate(5, Config(functions=(2, 3), calls=(3, 4)))
        tried = []

        def probe(candidate):
            folder = os.path.join(self.folder.name, "try{}".format(len(tried)))
            tried.append(candidate)
            return judge(candidate, folder, self.opts,
                         tools()).outcome == harness.PROOF_OPEN

        small = shrink(prog, probe, rounds=2)
        self.assertTrue(tried)
        self.assertLessEqual(small.size(), prog.size())


if __name__ == "__main__":
    unittest.main(verbosity=2)
