"""Raw census invariants. No host effects or compiler build needed."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import check_types_census as census
import raw_runs as raw


def outcome(status, out="", err=""):
    return dict(status=status, out=out, err=err, rc=int(status != "ok"), wall_ns=1)


class RawRuns(unittest.TestCase):
    def test_source_root_controls_only_y3_inputs(self):
        directory = "tests/yulang/regressions/runtime"
        name = f"{directory}/example.yu"
        with TemporaryDirectory() as tmp, patch.object(census, "MAIN_DIRS", [directory]), \
                patch.object(census, "git") as git:
            git.side_effect = [name.encode() + b"\0", b"original"]
            frozen = Path(tmp) / "frozen"
            (frozen / directory).mkdir(parents=True)
            (frozen / name).write_text("port")
            (frozen / "spec").mkdir()
            (frozen / "spec/example.md").write_text("```yulang\n42\n```")
            files = census.extract(tmp, source_root=frozen, migrated=True)
            self.assertEqual([Path(f).read_text() for f in files],
                             ["original", "port", "42\n", "original"])
            self.assertIn(raw.REVISION, git.call_args_list[0].args)
            git.assert_called_with("show", f"{raw.REVISION}:{name}")

    def test_pinned_contracts_select_one_execution_per_file(self):
        rows = raw.contracts()
        self.assertEqual(len(rows), 128)
        self.assertEqual(sum(bool(c.get("temp_files")) for c in rows.values()), 27)
        self.assertEqual(sum("expect_contents" in f for c in rows.values()
                             for f in c.get("temp_files", [])), 20)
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
            row = raw.measure("yu", root, (path.name, "raw", case), {path: data}, {}, 5,
                              raw_placeholders=True)
            self.assertEqual(invoke.call_args.args[2], ["run", "--host", "unsupported", path.name])
            self.assertEqual(path.read_bytes(), data)
            self.assertFalse(row["expanded"])
            self.assertIsNone(row["contract_match"])
            self.assertEqual(row["input_sha256"], row["executed_sha256"])
            self.assertEqual(row["fixtures"], 1)
            self.assertEqual(json.loads(row["stdout"]), "ok\r\n")
            self.assertTrue(row["normal"])
            self.assertFalse(row["matched"])
            path.write_bytes(b"my path = {{file}}\n")
            with self.assertRaises(ValueError):
                raw.measure("yu", root, (path.name, "raw", case), {path: data}, {}, 5,
                            raw_placeholders=True)
            self.assertEqual(invoke.call_count, 2)

    def test_staging_replaces_only_markers_and_preserves_original_and_line_endings(self):
        data = b"({{file}}, {{dir}}, {{missing}}, {{file}})\r\n"
        case = dict(name='path "quoted"\\dir', kind="run", expect_stdout="ok\n", expect_stderr="",
                    temp_files=[
                        dict(placeholder="{{file}}", contents="a\r\n", as_str=True,
                             expect_contents="b\r\n"),
                        dict(placeholder="{{dir}}", directory=True),
                        dict(placeholder="{{missing}}", missing=True),
                    ])
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            original = root / "raw.yu"
            original.write_bytes(data)
            paths = []

            def invoke(binary, cwd, args, timeout):
                path = Path(args[-1])
                paths.append(path)
                self.assertEqual(path.name, "main.yu")
                self.assertNotEqual(path.parent, root)
                text = path.parent / "temp-0.txt"
                self.assertEqual(text.read_bytes(), b"a\r\n")
                self.assertTrue((path.parent / "temp-1.dir").is_dir())
                self.assertFalse((path.parent / "temp-2.txt").exists())
                literal = json.dumps(str(text))
                self.assertIn(r'path \"quoted\"\\dir', literal)
                wrap = "(std::text::path::of_bytes (std::text::str::to_bytes {}))"
                folder = wrap.format(json.dumps(str(path.parent / "temp-1.dir")))
                missing = wrap.format(json.dumps(str(path.parent / "temp-2.txt")))
                expected = f"({literal}, {folder}, {missing}, {literal})\r\n"
                self.assertEqual(path.read_bytes(), expected.encode())
                self.assertEqual(original.read_bytes(), data)
                if args[0] == "run":
                    text.write_bytes(b"b\r\n")
                return outcome("ok", "ok\n")

            with patch.object(raw, "invoke", invoke):
                row = raw.measure("yu", root, (original.name, "raw", case), {original: data}, {}, 5)
            self.assertEqual(paths, [paths[0], paths[0]])
            self.assertFalse(paths[0].parent.exists())
            self.assertEqual(row["input_sha256"], raw.sha(data))
            self.assertNotEqual(row["executed_sha256"], raw.sha(data))
            self.assertTrue(row["expanded"])
            self.assertTrue(row["contract_match"])
            self.assertEqual(row["file_checks"], 1)
            self.assertEqual(json.loads(row["file_mismatches"]), [])

    def test_matching_stdout_does_not_hide_file_or_stderr_mismatch(self):
        data = b"{{file}}"
        with TemporaryDirectory() as tmp, patch.object(raw, "invoke") as invoke:
            root = Path(tmp)
            path = root / "raw.yu"
            path.write_bytes(data)
            for expected, stderr, failures in [("a\n", "", ["{{file}}"]),
                                                ("a\r\n", "unexpected", [])]:
                fixture = dict(placeholder="{{file}}", contents="a\r\n", expect_contents=expected)
                case = dict(name="store", kind="run", expect_stdout="ok\n", expect_stderr="",
                            temp_files=[fixture])
                invoke.side_effect = [outcome("ok"), outcome("ok", "ok\n", stderr)]
                row = raw.measure("yu", root, (path.name, "raw", case), {path: data}, {}, 5)
                self.assertTrue(row["matched"])
                self.assertFalse(row["contract_match"])
                self.assertEqual(json.loads(row["file_mismatches"]), failures)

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
