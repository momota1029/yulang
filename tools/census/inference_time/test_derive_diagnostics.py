"""Only the approved Y2 negative fixtures may lose an empty success."""

from io import StringIO
import json
from types import SimpleNamespace
import unittest

from measure import public_changes, public_outcome, request
from report import compare


UNKNOWN = "main__tests_yulang_regressions_diagnostics/derive_unknown_via_field.yu"
UNSATISFIED = "main__tests_yulang_regressions_diagnostics/derive_unsatisfied_field.yu"
MISSING = 'UnknownDeriveField { owner: "point", field: "missing" }'
NO_EQ = 'UnsatisfiedDerive { role: "Eq", owner: "point", field: "value" }'
OK = {"status": "ok", "out": ""}


def diagnostic(key, cause):
    path = "/candidate/corpus/" + key
    return {"file": path, "cause": cause, "rc": 1, "status": "error", "out": "",
            "err": f"{path}:12..36: {cause}"}


class DeriveDiagnostics(unittest.TestCase):
    def test_negative_fixtures_are_not_type_improvements(self):
        sample = {"calls": [0] * 7, "constraints": [0] * 6, "ns": [0] * 7}
        for key, cause in [(UNKNOWN, MISSING), (UNSATISFIED, NO_EQ)]:
            with self.subTest(key=key):
                self.assertEqual(public_outcome(key, OK, OK), {})
                bad = diagnostic(key, cause)
                self.assertEqual(public_changes(key, OK, bad), [])
                outcome = public_outcome(key, OK, bad)
                self.assertEqual(outcome, {"expected_diagnostic": cause})
                row = compare({"file": key, "status": ["ok", "error"],
                               "diagnostics": [None, bad["err"]],
                               "samples": [[sample], [sample]], **outcome})
                self.assertEqual(row["expected_diagnostic"], cause)
                self.assertEqual(row["improvements"], "")

    def test_unrelated_error_requires_the_exact_annotation(self):
        key = "main__tests_yulang_regressions_diagnostics/error_auto_up_no_from.yu"
        bad = diagnostic(key, "InconsistentTypes")
        with self.assertRaises(ValueError):
            public_outcome(key, OK, bad)
        bad["err"] = bad["err"].replace("12..36", "172..180")
        self.assertEqual(public_outcome(key, OK, bad), {"expected_diagnostic": "InconsistentTypes"})
        with self.assertRaises(ValueError):
            public_outcome(key.replace("no_from", "annotation"), OK, bad)

    def test_other_errors_or_disappearing_public_types_still_fail(self):
        unknown = diagnostic(UNKNOWN, MISSING)
        other = UNKNOWN.replace("main__", "stripped__")
        for key, base, candidate in [
            (other, OK, diagnostic(other, MISSING)),
            (UNKNOWN, OK, diagnostic(UNKNOWN, NO_EQ)),
            (UNSATISFIED, OK, diagnostic(UNSATISFIED, MISSING)),
            (UNKNOWN, OK, diagnostic(UNKNOWN, "Unsupported(StructField)")),
            (UNKNOWN, OK, diagnostic(UNKNOWN, MISSING.replace("point", "other"))),
            (UNSATISFIED, OK, diagnostic(UNSATISFIED, NO_EQ.replace("Eq", "Ord"))),
            (UNKNOWN, OK, dict(unknown, err=unknown["err"].replace("missing", "x"))),
            (UNKNOWN, OK, dict(unknown, err=unknown["err"].replace(UNKNOWN, other))),
            (UNKNOWN, OK, dict(unknown, err="extra error\n" + unknown["err"])),
            (UNKNOWN, OK, dict(unknown, out="x: int\n")),
            (UNKNOWN, OK, dict(unknown, status="panic")),
            (UNKNOWN, dict(OK, out="x: int\n"), unknown),
            (UNKNOWN, dict(OK, status="ok_ellipsis", out="x: …\n"), unknown),
        ]:
            with self.subTest(key=key, base=base, candidate=candidate), self.assertRaises(ValueError):
                public_changes(key, base, candidate)

    def test_probe_error_must_agree_on_the_whole_range_and_cause(self):
        expected = diagnostic(UNKNOWN, MISSING)

        def probe(output):
            stream = StringIO(json.dumps([output, {}]))
            return request(SimpleNamespace(stdin=StringIO(), stdout=stream), expected["file"], expected)

        path = expected["file"]
        expected_primary = path + ":12..36: " + MISSING
        self.assertEqual(probe({"Err": expected_primary}), ({}, "12..36: " + MISSING))
        for output in [{"Ok": ""}, {"Err": path + ":2..36: " + MISSING},
                       {"Err": path + ":12..36: " + NO_EQ},
                       {"Err": path + ".other:12..36: " + MISSING}]:
            with self.subTest(output=output), self.assertRaises(ValueError):
                probe(output)
        expected["err"] += "\n    --> line 2\nhint: additional context"
        self.assertEqual(probe({"Err": expected_primary}), ({}, "12..36: " + MISSING))
        expected["err"] = "help first\n" + path + ":2..36: " + MISSING + "\n" + expected_primary
        with self.assertRaises(ValueError):
            probe({"Err": expected_primary})


if __name__ == "__main__":
    unittest.main()
