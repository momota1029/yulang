"""Isolate the annotated step on non-aligned inputs."""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "2026-12-29-prefix-types"))
from typed import annotated

if __name__ == "__main__":
    for name in ("append", "front", "spread", "rational"):
        src, out = annotated(Path(sys.argv[1]), name, 1250)
        data = src.read_text().replace("my ys =", "say 0\nmy ys =").replace("say (builtin", "say 1\nsay (builtin")
        src.write_text(data)
        out.write_text("0\n1\n" + out.read_text())
