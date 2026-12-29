"""Place markers outside complete for a shorter scan under Callgrind."""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "2026-12-29-branch-appends"))
from pairs import prepare

if __name__ == "__main__":
    for name in ("pick", "reversed"):
        src, out = prepare(Path(sys.argv[1]), name, 1200)
        data = src.read_text().replace("my (u,v)", "say 0\nmy (u,v)").replace("say (builtin", "say 1\nsay (builtin")
        src.write_text(data)
        out.write_text("0\n1\n" + out.read_text())
