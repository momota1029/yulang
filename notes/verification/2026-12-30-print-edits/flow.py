"""Check a fresh process against an uncached print at every revision."""
import csv
from hashlib import sha256
import os
from pathlib import Path
from runpy import run_path
import subprocess
import sys

here=Path(__file__).resolve().parents[1]
tools=run_path(str(here/"2026-12-30-typesetting-costs/pages.py"))
stamp=10**18

def main(root,cli):
    assert not root.exists()
    tools["sources"](root)
    small=(root/"short/article.yu").read_text()
    math=(root/"math/article.yu").read_text()
    book=root/"entry.yu"
    cache=root/"private"
    cache.mkdir(mode=0o700)
    data=root/"data.yu"
    out=csv.writer(sys.stdout,lineterminator="\n")
    out.writerow(["case","status","preserved","bytes","digest","out","err"])
    def probe(name,text,expect=None,*,arg="one",dest="out.pdf",missing=False,warning=False):
        book.write_text(text)
        os.utime(book,ns=(stamp,stamp))
        target=root/dest
        def run(on):
            env=dict(os.environ,SOURCE_DATE_EPOCH="1800000000",XDG_CACHE_HOME=str(cache))
            for key in ("YUAMI_CACHE","YULANG_CACHE"):
                if on: env.pop(key,None)
                else: env[key]="off"
            if missing: env["YUMARK_FONTS"]=str(root/"none")
            target.unlink(missing_ok=True)
            proc=subprocess.run([cli,book.name,"-o",dest,"--",arg],cwd=root,env=env,
                                capture_output=True,timeout=100)
            if (proc.returncode!=0)!=missing:
                sys.stderr.buffer.write(proc.stderr[:1000])
                raise ValueError((name,proc.returncode))
            return proc.returncode,proc.stdout,proc.stderr,target.read_bytes() if target.exists() else b""
        expected=run(False)
        current=run(True)
        assert current==expected,name
        status,stdout,stderr,pdf=current
        assert bool(pdf)!=missing,name
        if missing: assert b"latinmodern-math.otf" in stderr
        if warning: assert stderr.startswith(b"warning:"),stderr[:200]
        images=list(cache.rglob("*.yuc"))
        assert len(images)==1,(name,len(images))
        image=images[0]
        reused=image.stat().st_mtime_ns==stamp
        if expect is not None: assert reused==expect,(name,reused)
        os.utime(image,ns=(stamp,stamp))
        short=lambda data:sha256(data).hexdigest()
        out.writerow([name,status,int(reused),len(pdf),short(pdf),short(stdout),short(stderr)])
        sys.stdout.flush()
        return stdout,pdf
    _,initial=probe("first",small,False)
    _,again=probe("same",small,True)
    assert again==initial
    _,edited=probe("longer",small.replace("Notes on intervals","More notes on two intervals"),True)
    assert initial!=edited
    _,shorter=probe("shorter",small.replace("Temi Narita","Lin"),True)
    assert shorter!=initial
    extra=small+"\nOne more paragraph.\n\nFinal text.\n"
    assert probe("add",extra,True)[1]!=initial
    assert probe("remove",small,True)[1]==initial
    probe("missing-font",extra,True,missing=True)
    probe("tex",extra,True,dest="other.tex")
    _,original=probe("formula",math,False)
    new=math.replace("sqrt(x^2+y^2)","sqrt(u^2+v^2+w^2)")
    assert probe("math-text",new,True)[1]!=original
    probe("math-undo",math,True)
    probe("prefix",small.replace("write_article",'say "fresh"\nwrite_article'),False)
    assert probe("code",small.replace("write_article",'say "other"\nwrite_article'),False)[0]==b"other\n"
    linked=small.replace("write_article","use mod data::*\nsay args::get()\nsay paper_serial\nwrite_article")
    data.write_text("pub paper_serial = 42\n")
    os.utime(data,ns=(stamp,stamp))
    assert probe("module",linked,False)[0]==b"[one]\n42\n"
    updated=linked.replace("Notes on intervals","Proof of intervals")
    assert probe("module-edit",updated,True,arg="two")[0]==b"[two]\n42\n"
    data.write_text("pub paper_serial = 43\n")
    os.utime(data,ns=(stamp,stamp))
    assert probe("module-change",linked,False)[0]==b"[one]\n43\n"
    assert probe("module-again",linked,True)[0]==b"[one]\n43\n"
    rule="case true:\n    printed_case -> say 3\n    _ -> say 4\n"
    warned=small.replace("write_article",rule+"write_article")
    prior=next(cache.rglob("*.yuc")).read_bytes()
    probe("warning",warned,True,warning=True)
    probe("warning-again",warned,True,warning=True)
    assert next(cache.rglob("*.yuc")).read_bytes()==prior

if __name__=="__main__":
    main(*[Path(a).resolve() for a in sys.argv[1:]])
