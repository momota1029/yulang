"""Raw census invariants. No host effects or compiler build needed."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import raw_runs as raw


def outcome(status, out="", err=""):
    return dict(status=status, out=out, err=err, rc=int(status != "ok"), wall_ns=1)


class RawRuns(unittest.TestCase):
    def test_pinned_contracts_select_one_execution_per_file(self):
        rows = raw.contracts()
        self.assertEqual(len(rows), 128)
        self.assertEqual(sum(bool(c.get("temp_files")) for c in rows.values()), 27)
        self.assertEqual(sum(not c.get("expect_success", True) for c in rows.values()), 28)
        self.assertEqual(sum(c["kind"] == "test" for c in rows.values()), 1)

    def test_original_bytes_include_placeholders_and_line_endings(self):
        case = dict(kind="run", print_roots=False, host="unsupported",
                    temp_files=[dict(placeholder="{{file}}")], expect_stdout="ok\n")
        data = b"my path = {{file}}\r\n"
        with TemporaryDirectory() as tmp, patch.object(raw, "invoke") as invoke:
            root = Path(tmp)
            path = root / "raw.yu"
            path.write_bytes(data)
            invoke.side_effect = [outcome("ok"), outcome("ok", "ok\r\n")]
            row = raw.measure("yu", root, (path.name, "raw", case), {path: data}, {}, 5)
            self.assertEqual(invoke.call_args.args[2], ["run", "--host", "unsupported", path.name])
            self.assertEqual(path.read_bytes(), data)
            self.assertEqual(row["fixtures"], 1)
            self.assertEqual(json.loads(row["stdout"]), "ok\r\n")
            self.assertTrue(row["normal"])
            self.assertFalse(row["matched"])
            path.write_bytes(b"my path = {{file}}\n")
            with self.assertRaises(ValueError):
                raw.measure("yu", root, (path.name, "raw", case), {path: data}, {}, 5)
            self.assertEqual(invoke.call_count, 2)

    def test_missing_or_partial_output_is_not_an_empty_reference(self):
        for old, reason in [
            ({}, "missing"),
            (dict(status="timeout", host="native"), "timeout"),
            (dict(status="error", host="native", out=""), "error"),
            (dict(status="ok", host="native", out="x" * 2048), "possibly_truncated"),
        ]:
            self.assertEqual(raw.reference({}, old), (reason, "", None))
        self.assertFalse(raw.score({}, outcome("ok"), None)["matched"])
        self.assertTrue(raw.score({}, outcome("ok"), "")["matched"])
        self.assertFalse(raw.score({}, outcome("timeout"), "")["matched"])
        self.assertEqual(raw.reference({"expect_stdout": ""}, {}), ("missing", "cases.toml", ""))

    def test_expected_error_needs_a_failing_command_and_both_streams(self):
        case = dict(expect_success=False, expect_stdout="summary\n",
                    expect_stderr_contains=["FAIL", "message"])
        for status, out, err, match in [
            ("error", "summary\n", "FAIL: message", True),
            ("ok", "summary\n", "FAIL: message", False),
            ("crash", "summary\n", "FAIL: message", False),
            ("error", "", "FAIL: message", False),
            ("error", "summary\n", "FAIL", False),
        ]:
            result = raw.score(case, outcome(status, out, err), case["expect_stdout"])
            self.assertFalse(result["normal"])
            self.assertFalse(result["matched"])
            self.assertEqual(result["diagnostic_match"], match)

    def test_clock_values_are_never_rewritten(self):
        with TemporaryDirectory() as tmp, patch.object(raw, "invoke") as invoke:
            root = Path(tmp)
            path = root / "clock.yu"
            data = b"std::time::clock::now()"
            path.write_bytes(data)
            invoke.side_effect = [outcome("ok"), outcome("ok", "2026-12-15T01:02:03Z\n")]
            ref = dict(status="ok", host="native", out="2026-12-15T01:02:02Z\n")
            row = raw.measure("yu", root, (path.name, "raw", {}), {path: data}, {"raw": ref}, 5)
            self.assertTrue(row["native_clock"])
            self.assertTrue(row["normal"])
            self.assertFalse(row["matched"])
