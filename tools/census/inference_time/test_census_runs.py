from pathlib import Path
from subprocess import CompletedProcess
from tempfile import TemporaryDirectory
import sys
import unittest
from unittest.mock import patch

import contract
import y2
from join_runs import diagnostic_output, indexed

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import demo


class CensusRuns(unittest.TestCase):
    def test_negative_success_cannot_count_toward_the_demo(self):
        self.assertFalse(demo.passed(dict(positive=False, status="ok")))
        self.assertFalse(demo.passed(dict(positive=True, status="ok_ellipsis")))
        self.assertTrue(demo.passed(dict(positive=True, status="ok")))
        case = dict(expect_stderr_contains=["unavailable", "clock"])
        self.assertFalse(demo.expected_diagnostic(case, dict(status="error", err="Unsupported")))
        self.assertTrue(demo.expected_diagnostic(case, dict(status="run_error", run_err="clock unavailable")))

    def test_negative_runs_compare_the_requested_renderer(self):
        entry = ("original", Path("demo/runtime/f.yu"), "f.yu",
                 dict(kind="run", expect_success=False, expect_stderr="run detail\n"))
        for rc, message, match in [(1, "run detail\n", True), (0, "run detail\n", False),
                                   (1, "wrong cause\n", False)]:
            check = dict(status="error", cause="InconsistentTypes", err="check detail")
            response = CompletedProcess([], rc, "", message)
            with self.subTest(rc=rc, message=message), patch.object(demo, "run_one", return_value=check), \
                    patch.object(demo.subprocess, "run", return_value=response) as launch:
                result = demo.check("yu", None, entry)
                self.assertEqual(launch.call_args.args[0][:2], ["yu", "run"])
                self.assertEqual(result["diagnostic_exact"], match)
                self.assertFalse(result["typed"])
                self.assertFalse(demo.passed(result))

    def test_failure_output_and_summary_must_both_match(self):
        summary = "test result: 1 passed; 1 failed\n"
        entry = ("original", Path("demo/runtime/f.yu"), "f.yu",
                 dict(kind="test", expect_success=False, expect_stdout=summary,
                      expect_stderr_contains=["FAIL suite::bad", "captured stdout:"]))
        for stdout in (summary, "", "leaked output\n" + summary):
            check = dict(status="ok", out="")
            response = CompletedProcess([], 1, stdout, "FAIL suite::bad\n  captured stdout:\n")
            with self.subTest(stdout=stdout), patch.object(demo, "run_one", return_value=check), \
                    patch.object(demo.subprocess, "run", return_value=response) as launch:
                result = demo.check("yu", None, entry)
                self.assertEqual(launch.call_args.args[0][:2], ["yu", "test"])
                self.assertEqual(result["diagnostic_exact"], stdout == summary)
                self.assertFalse(demo.passed(result))

    def test_negative_transcript_distinguishes_empty_and_missing(self):
        row = dict(file="/tmp/demo/runtime/f.yu", positive=False, run="")
        self.assertEqual(diagnostic_output(row, "run"), '""')
        self.assertEqual(diagnostic_output(row, "run_err"), "")
        row["run_err"] = "failed /tmp/demo/fixtures/f.yu/temp-0.txt\n"
        self.assertEqual(diagnostic_output(row, "run_err"), '"failed fixtures/f.yu/temp-0.txt\\n"')
        self.assertEqual(diagnostic_output(dict(row, positive=True), "run_err"), "")

    def test_host_selection_survives_stripping(self):
        manifest = '''[[case]]
file = "regressions/runtime/file_write_text_unsupported_host.yu"
host = "unsupported"
'''
        with patch.object(contract.subprocess, "check_output", return_value=manifest):
            providers = contract.hosts()
        for kind in ("main", "stripped", "migrated"):
            key = kind + "__tests_yulang_regressions_runtime/file_write_text_unsupported_host.yu"
            self.assertEqual(providers[key], "unsupported")

    def test_reset_between_repetitions(self):
        fixtures = [dict(placeholder="{{file}}", contents="start"),
                    dict(placeholder="{{dir}}", directory=True, as_str=True)]
        with TemporaryDirectory() as folder:
            directory = Path(folder)
            source = demo.materialize("{{file}} {{dir}}", fixtures, directory)
            self.assertIn("std::text::path::of_bytes", source)
            self.assertTrue((directory / "temp-1.dir").is_dir())
            path = directory / "temp-0.txt"
            path.write_text("next")
            demo.materialize(None, fixtures, directory)
            self.assertEqual(path.read_text(), "start")
            with self.assertRaises(ValueError):
                demo.materialize("", fixtures, directory)

    def test_timing_and_cache_hit(self):
        self.assertEqual(y2.parse("  run.vm_eval: 2.1ms\n  run.runtime_execute: 32us\n"),
                         {"vm_eval": 2_100_000, "runtime_execute": 32_000})
        self.assertNotIn("build_poly", y2.parse("  run.cache: hit\n  run.build_poly: 0us\n"))

    def test_duplicate_keys_are_rejected(self):
        with self.assertRaises(ValueError):
            indexed([dict(file="f"), dict(file="f")])
