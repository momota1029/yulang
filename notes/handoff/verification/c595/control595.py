"""Replay one-field differential controls at the trusted Lean input."""
from pathlib import Path
import subprocess
import tempfile
import sys

d=Path(__file__).resolve().parent
lean=Path(sys.argv[1]).resolve()
src=(d/"rust-origins.tsv").read_text().splitlines()
raw=(d/"parser-stats.txt").read_text().splitlines()

def row(f,i,s):
    return next(j for j,l in enumerate(src) if
                (lambda c:(c[0],c[1],c[5]))(l.split("\t")) == (f,i,s))

a=row("duplicate-parent.yu","7","whereRhs")
b=row("duplicate-parent.yu","8","whereRhs")
r1=src[a].split("\t"); r2=src[b].split("\t")
assert r1[-1]==r2[-1]=="'r" and r1[10:12]!=r2[10:12]
i_raw=next(j for j,s in enumerate(raw) if s.startswith("RAW\tunicode-before-owner.yu\t7\twhereRhs\t"))
p=raw[i_raw].split("\t")
assert p[4:]==["317","320"]

with tempfile.TemporaryDirectory(prefix="c595-check-") as q:
    q=Path(q)
    def validate(label,rows,stats,should_mention):
        a=q/"input.tsv"; b=q/"stats.txt"; c=q/"Test.lean"
        a.write_text("\n".join(rows)+"\n")
        b.write_text("\n".join(stats)+"\n")
        if label == "trimmed instead of raw":
            cmd=[sys.executable,d/"emit_raw_lean.py",a,b,c]
        else:
            cmd=[sys.executable,d/"emit_cst_lean.py",a,c]
        subprocess.run(cmd,check=True,capture_output=True)
        s=subprocess.run([lean,"-j","1","--trust=0","-DwarningAsError=true",
                          "--root="+str(q),c],text=True,capture_output=True,timeout=60)
        out=s.stdout+s.stderr
        assert s.returncode==1 and "decide" in out and "is false" in out and should_mention in out,out
        print(label+": rejected by strict Lean comparison")

    wrong=src.copy()
    v=r1.copy();v[1]=r2[1];wrong[a]="\t".join(v)
    validate("same token, wrong owner",wrong,raw,"rustDuplicate")
    wrong=src.copy()
    v=r1.copy();v[7]="typeCallTail";wrong[a]="\t".join(v)
    validate("same span, wrong immediate parent",wrong,raw,"rustDuplicate")
    wrong=src.copy()
    assert src[0].startswith("seed-capture.yu") and src[1].startswith("seed-capture.yu")
    wrong[0],wrong[1]=wrong[1],wrong[0]
    validate("same valid rows, transposed sequence",wrong,raw,"rustSeed")
    wrong_raw=raw.copy();p[4]="318";wrong_raw[i_raw]="\t".join(p)
    validate("trimmed instead of raw",src,wrong_raw,"rawUnicode")
