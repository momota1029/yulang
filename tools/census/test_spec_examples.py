"""Specification inventory and contract checks. No compiler or network required."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import check_types_census as census
from spec_blocks import Block, blocks
from spec_cases import Book, Case, Gap, register
import spec_examples as spec


class Inventory(unittest.TestCase):
    def test_every_live_program_is_reviewed(self):
        examples = register(spec.programs(blocks(spec.ROOT / "spec")))
        self.assertTrue(examples)
        self.assertTrue(any(e.block.language == "yu" for e in examples))
        self.assertTrue(any(e.block.language == "yuami" for e in examples))
        self.assertTrue(any(e.block.file == "yumark.md" for e in examples))

    def test_quoted_fences_raw_bytes_and_markdown_margin(self):
        with TemporaryDirectory() as d:
            doc = Path(d) / "03.md"
            doc.write_bytes(("intro\r\n  ~~~~yu attr\r\n    上\r\n  ~~~\r\n 下\r\n  ~~~~\r\n"
                             "```text\n~~~yu\n~~~\n```\n  ```yulang\n  1\n  ````").encode())
            a, b, c = blocks(d)
            self.assertEqual(a.site, "03.md:2")
            self.assertEqual(a.raw, "    上\r\n  ~~~\r\n 下\r\n")
            self.assertEqual(a.body, "  上\r\n~~~\r\n下\r\n")
            self.assertEqual(b.raw, "~~~yu\n~~~\n")
            self.assertEqual(c.body, "1\n")
            self.assertEqual(list(spec.programs([a, b, c])), [a, c])
            doc.write_text("~~~yulang\none\n", encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "unclosed"):
                list(blocks(d))

    def test_no_silent_omissions_or_ambiguous_anchors(self):
        a = Block("03-one.md", 4, "yu", 0, "my x = 1\n")
        b = Block("03-one.md", 9, "yu", 0, "my x = 2\n")
        book = Book([a, b])
        ch = book.chapter("03")
        with self.assertRaisesRegex(ValueError, "2 examples"):
            ch("my x")
        with self.assertRaisesRegex(ValueError, "0 examples"):
            ch("removed")
        e = ch("1")
        with self.assertRaisesRegex(ValueError, "duplicate"):
            ch("1")
        with self.assertRaisesRegex(ValueError, "not verbatim"):
            e.add(part="my x = 4")
        e.add()
        with self.assertRaisesRegex(ValueError, b.site):
            book.validate()
        ch("2").note = "signature fragment"
        book.validate()
        with self.assertRaisesRegex(ValueError, "unclassified"):
            list(spec.programs([Block("03.md", 2, "mystery", 0, "abc")]))

    def test_contracts_cannot_discard_expectations(self):
        for bad in (dict(at="x"), dict(reject="Syntax", tests=1), dict(roots="1", tests=1),
                    dict(gap=Gap("type", "InconsistentTypes", "missing"))):
            book = Book([Block("03.md", 4, "yu", 0, "x\n")])
            book.chapter("03")("x").add(**bad)
            with self.assertRaises(ValueError):
                book.validate()


class Results(unittest.TestCase):
    ok = dict(rc=0, out="value: int\n", err="warning: entry.yu:2..3: unreachable\n")

    def test_execution_types_and_diagnostics_are_independent(self):
        test = Case("value", stdout="v\n", roots="3", types=("value: int",), warning="unreachable")
        run = dict(rc=0, out="v\nrun roots [3]\n")
        self.assertEqual(spec.verdict(test, self.ok, run)[0], "ok")
        for check, result in [(self.ok, None), (dict(self.ok, err=""), run),
                              (dict(self.ok, out="value: int | str\n"), run),
                              (self.ok, dict(run, out="v\nrun roots [0]\n"))]:
            self.assertEqual(spec.verdict(test, check, result)[0], "failed")
        self.assertEqual(spec.verdict(Case("test", tests=1), self.ok,
                                      dict(rc=0, out="test result: 1 passed; 0 failed\n"))[0], "ok")

    def test_gap_requires_exact_cause_and_site_and_cannot_go_stale(self):
        with self.assertRaises(ValueError):
            Gap("type", "Unsupported", "x")
        case = Case("x y", reject="Unknown", at="y", gap=Gap("type", "Unsupported(Member)", "x"))
        observed = dict(rc=1, cause="Unsupported(Member)", at="x")
        self.assertEqual(spec.verdict(case, observed)[0], "gap")
        for check in [dict(observed, cause="Other"), dict(observed, at="y"),
                      dict(observed, cause="Unknown"), self.ok]:
            self.assertEqual(spec.verdict(case, check)[0], "failed")
        expected = dict(rc=1, cause="Unknown", at="y")
        self.assertEqual(spec.verdict(case, expected)[0], "changed")
        self.assertEqual(spec.verdict(Case("y", reject="Unknown", at="y"), expected)[0], "ok")

    def test_duplicate_requires_the_second_occurrence_after_utf8(self):
        case = Case("先 id id 後", reject='Duplicate("id")', at="id", occurrence=2)
        observed = dict(rc=1, cause=case.reject, at="id", span=[7, 9])
        self.assertEqual(spec.verdict(case, observed)[0], "ok")
        self.assertEqual(spec.verdict(case, dict(observed, span=[4, 6]))[0], "failed")
        with self.assertRaises(ValueError):
            Case("x", at="x", occurrence=2).expected_span()

    @patch("subprocess.run")
    def test_primary_diagnostic_uses_byte_offsets_and_skips_hints_and_warnings(self, run):
        with TemporaryDirectory() as d:
            directory = Path(d)
            file = directory / "entry.yu"
            file.write_bytes("あい".encode())
            stderr = (f"warning: {file}:0..3: warning\n{file}:3..6: RefutableParameter\n"
                      "hint: try case\n")
            run.return_value = subprocess.CompletedProcess([], 1, b"", stderr.encode())
            result = spec.invoke("yu", directory, spec.CHECK, 10)
            self.assertEqual((result["at"], result["cause"]), ("い", "RefutableParameter"))
            run.return_value = subprocess.CompletedProcess([], 1, "", stderr)
            result = census.run_one("yu", str(file), {str(file)})
            self.assertEqual((result["snippet"], result["cause"]), ("い", "RefutableParameter"))

    @patch("subprocess.run")
    def test_crashes_timeouts_and_invalid_spans_never_count_as_rejections(self, run):
        with TemporaryDirectory() as d:
            directory = Path(d)
            (directory / "entry.yu").write_bytes(b"x")
            for code, error, exception in [
                (101, b"", RuntimeError), (1, b"panicked at main", RuntimeError),
                (1, b"stack overflow", RuntimeError), (1, b"entry.yu:0..3: Bad", ValueError),
            ]:
                run.return_value = subprocess.CompletedProcess([], code, b"", error)
                with self.assertRaises(exception):
                    spec.invoke("yu", directory, spec.CHECK, 10)
            run.side_effect = subprocess.TimeoutExpired("yu", 10)
            with self.assertRaises(subprocess.TimeoutExpired):
                spec.invoke("yu", directory, spec.CHECK, 10)


class ExitStatus(unittest.TestCase):
    def test_strict_fails_on_known_gaps_and_default_requires_review_on_change(self):
        for status, strict, expected in [
            ("ok", True, 0),
            ("gap", False, 0),
            ("gap", True, 1),
            ("changed", False, 1),
            ("failed", False, 1),
        ]:
            args = ["spec_examples.py", "--bin", __file__]
            if strict:
                args.append("--strict")
            row = dict(site="03.md:1", raw=dict(rc=1), cases=[dict(status=status, detail="x")])
            with self.subTest(status=status, strict=strict), patch("sys.argv", args), \
                    patch.object(spec, "register", return_value=[object()]), \
                    patch.object(spec, "exercise", return_value=row), redirect_stdout(StringIO()):
                self.assertEqual(spec.main(), expected)


if __name__ == "__main__":
    unittest.main()
