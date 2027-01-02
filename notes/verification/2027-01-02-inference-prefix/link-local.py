"""Link the isolated table comparison against the release dependencies."""
import sys
import subprocess
from pathlib import Path
p=Path(sys.argv[1])
release=p/"build/release"
dirs=[release/"deps",*release.glob("build/*/*/out")]
args=["rustc","--edition=2024","-O","-Dwarnings",Path(__file__).with_name("local.rs")]
for d in dirs:
    args+=["-L",f"dependency={d}","-L",f"native={d}"]
for name in ("libc","mimalloc","yu_syntax"):
    artifacts=sorted(a for d in dirs for a in d.glob(f"lib{name}-*.rlib"))
    args+=["--extern",f"{name}={artifacts[0]}"]
subprocess.run([*args,"-o",p/"local"],check=True)
