import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

from measure import public_changes, recorded_input


def ok(text):
    status = "ok_ellipsis" if "…" in text else "ok"
    return {"status": status, "out": text}


class PublicChanges(unittest.TestCase):
    def test_only_whole_missing_types_can_improve(self):
        source = ok("m::a: …\nb: 'a -> 'a\nc: …\n")
        self.assertEqual(public_changes("file", source, source), [])
        self.assertEqual(public_changes("file", source, ok("m::a: int\nb: 'a -> 'a\nc: …\n")),
                         [{"line": 1, "name": "m::a", "before": "…", "after": "int"}])
        changes = public_changes("file", source, ok("m::a: int\nb: 'a -> 'a\nc: str\n"))
        self.assertEqual([c["name"] for c in changes], ["m::a", "c"])

    def test_do_not_renumber_rename_or_rewrite_types(self):
        source = ok("m::a: …\nb: int\n")
        for bad in ["a: str\nb: int\n", "b: int\nm::a: str\n", "m::a: str\n",
                    "m::a: str\nb: int", "m::a: str\nb: int\nc: int\n", "m::a: \nb: int\n",
                    "m::a: list …\nb: int\n", "m::a: str\nb: bool\n", "m::a:  str\nb: int\n"]:
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                public_changes("file", source, ok(bad))
        with self.assertRaises(ValueError):
            public_changes("file", source, {"status": "error"})
        with self.assertRaises(ValueError):
            public_changes("file", ok("a: list …\n"), ok("a: list int\n"))
        with self.assertRaises(ValueError):
            public_changes("file", ok("x: int\n"), ok("x: …\n"))


    def test_recorded_input_preserves_verified_path_spelling(self):
        with TemporaryDirectory() as folder:
            root = Path(folder)
            corpus = root / "corpus"
            corpus.mkdir()
            file = corpus / "main.yu"
            file.write_text("say 1")
            alias = root / "alias"
            alias.symlink_to(corpus, target_is_directory=True)
            recorded = alias / "main.yu"
            self.assertEqual(recorded_input(root, "main.yu", {"file": str(recorded)}), recorded)
            with self.assertRaises(ValueError):
                recorded_input(root, "main.yu", {"file": str(alias / "other.yu")})


if __name__ == "__main__":
    unittest.main()
