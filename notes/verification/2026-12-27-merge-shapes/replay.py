"""Compile the selected tree's shape.rs with the isolated merge driver."""
from pathlib import Path
import subprocess
import sys

w = Path(sys.argv[1]).resolve()
version = sys.argv[2]
source = Path("crates/yu-core/src/effect/nominal/syntax/script/rows")
dest = w / ("replay-" + version)
dest.mkdir(exist_ok=True)
for file in ("shape.rs", "product/ports.rs"):
    code = (source / file).read_text().replace("//!", "//")
    (dest / Path(file).name).write_text(code)
product = (source / "product.rs").read_text()
fields = product[product.index("#[derive("):product.index("/// A tree")]
maps = product[product.index("pub(super) type Product"):product.index("// §3.1")]
(dest / "product.rs").write_text(fields + maps)
(dest / "main.rs").write_text(Path(__file__).with_suffix(".rs").read_text())
deps = w / "target-before/release/build"
args = ["rustc", "--edition=2024", "-C", "opt-level=3", str(dest / "main.rs"),
        "--extern", "mimalloc=" + str(next(deps.rglob("libmimalloc-*.rlib")))]
for folder in deps.glob("*/*/out"):
    args.extend(["-L", "dependency=" + str(folder)])
subprocess.run([*args, "-o", str(w / ("merge-" + version))], check=True)
