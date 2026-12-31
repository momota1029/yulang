"""Unit checks for symbol selection. Nothing here invokes a toolchain."""
from pathlib import Path
import runpy
import unittest

script = Path(__file__).resolve().parents[3] / "scripts/release/build-ordered.py"
order = runpy.run_path(str(script))


class OrderTests(unittest.TestCase):
    def test_own_object_and_function_entries_only(self):
        binary = Path("/tmp/path with spaces/yuami")
        table = {"caller": 10, "other": 20, "callee": 30}
        trace = ["ob=/lib/other\n", "fn=other\n", f"ob={binary}\n", "fn=caller\n",
                 "cob=/lib/other\n", "cfn=callee\n", "fn=unknown\n", "fn=caller\n",
                 "ob=/tmp/path with spaces/yuami-bak\n", "fn=other\n"]
        self.assertEqual(order["executed"](trace, binary, table), {"caller"})

    def test_wrong_binary_is_reported(self):
        with self.assertRaisesRegex(ValueError, "no matching"):
            order["executed"](["ob=/tmp/other", "fn=run"], Path("/tmp/app"), {"run": 0})

    def test_shared_before_single_then_original_address(self):
        table = {"late": 99, "early": 10, "common": 100, "unused": 1, "alias": 10}
        profiles = [{"early", "common", "late"}, {"common", "alias"}]
        self.assertEqual(order["ordered"](table, profiles), ["common", "alias", "early", "late"])


if __name__ == "__main__":
    unittest.main()
