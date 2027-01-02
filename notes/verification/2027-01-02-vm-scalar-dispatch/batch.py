"""Only the two finalists. Amortize interruptions over several complete calls."""
from pathlib import Path
import sys

d = Path(sys.argv[1])
path = d / "old/notes/verification/2027-01-01-vm-literals/bench.py"
src = path.read_text()
i = src.index("def cases(d):")
j = src.index("assert len(os.sched_getaffinity", i)
src = src[:i] + '''def cases(d):
    return {
        "math": (d / "input/math/article.yu", 3),
        "paper": (d / "input/paper/article.yu", 8),
        "fit": (Path("examples/22_variable_fit.yu"), 128),
    }


''' + src[j:]
exec(compile(src, str(path), "exec"), {"__file__": str(path)})
