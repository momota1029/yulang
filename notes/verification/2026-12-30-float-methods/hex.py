"""In a disposable copy, print the IEEE bits held at the final output boundary."""
from pathlib import Path
import sys

path = Path(sys.argv[1]) / "crates/yu-core/src/recursive/branch.rs"
source = path.read_text()
old = "Self::Float(bits) => numbers::display(f64::from_bits(*bits), f),"
assert source.count(old) == 1
path.write_text(source.replace(old, 'Self::Float(bits) => write!(f, "{bits:016x}"),'))
