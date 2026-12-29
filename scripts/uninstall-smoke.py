"""Check the packaged CLI's own cache using an isolated profile and prefix."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile


def check(cli, root):
    home, legacy, prefix = root / "home", root / "legacy", root / "prefix"
    for path in (home, legacy, prefix):
        path.mkdir(mode=0o700)
    # Both stores must be private to this check, even on hosts using a
    # different default for the old Yulang2 artifact cache.
    env = dict(os.environ, HOME=str(home), USERPROFILE=str(home), LOCALAPPDATA=str(home),
               XDG_CACHE_HOME=str(home), YULANG_CACHE_DIR=str(legacy), YULANG_NO_MODIFY_PATH="1")
    env.pop("YULANG_CACHE", None)
    env.pop("YUAMI_CACHE", None)
    (legacy / "artifact").write_text("old")
    entry = root / "main.yu"
    entry.write_text("mod data:\n    pub score = 42\nsay: data::score\n")
    result = subprocess.run([cli, "run", entry], cwd=root, env=env, text=True,
                            check=True, capture_output=True, timeout=30)
    assert result.stdout == "42\n" and not result.stderr, result
    image, = home.rglob("*.yuc")
    checked = image.parent
    key = checked / "key"
    assert key.is_file()
    sibling = checked.parent / "other"
    sibling.write_text("keep")

    scripts = Path(__file__).resolve().parent
    if sys.platform == "win32":
        command = ["pwsh", "-NoProfile", "-NonInteractive", "-File", scripts / "uninstall.ps1",
                   "-Prefix", prefix, "-NoModifyPath"]
        purge = "-PurgeCache"
    else:
        command = ["sh", scripts / "uninstall.sh", "--prefix", prefix, "--no-modify-path"]
        purge = "--purge-cache"

    def uninstall(*args):
        subprocess.run([*command, *args], env=env, cwd=root, check=True,
                       stdout=subprocess.PIPE, timeout=30)

    uninstall()
    assert image.is_file() and key.is_file() and legacy.exists()
    uninstall(purge)
    assert not legacy.exists()
    assert not image.exists() and not key.exists(), "saved source or cache key left behind"
    assert sibling.read_text() == "keep"
    uninstall(purge)
    assert sibling.read_text() == "keep"

    if sys.platform != "win32":
        # The compiler would refuse to store anything under a symlink.
        # A link now at the old location must not redirect removal either.
        moved = root / "relocated"
        checked.parent.rename(moved)
        (moved / "checked").mkdir()
        sentinel = moved / "checked" / "keep"
        sentinel.write_text("untouched")
        checked.parent.symlink_to(moved, target_is_directory=True)
        uninstall(purge)
        assert sentinel.read_text() == "untouched"


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("The smoke checks require Python assertions")
    with tempfile.TemporaryDirectory() as temporary:
        check(Path(sys.argv[1]).resolve(strict=True), Path(temporary).resolve())
    print("release smoke: explicit cache removal ok")
