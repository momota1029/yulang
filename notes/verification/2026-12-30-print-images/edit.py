"""Fresh process on every run, with unchanged, new and edited source texts."""
import csv
import os
from pathlib import Path
import random
from runpy import run_path
import sys

tools=run_path(str(Path(__file__).resolve().parents[1]/"2026-12-30-typesetting-costs/pages.py"))


def main(root,cli,rounds,*,reuse_edit=False):
    if len(os.sched_getaffinity(0))!=1 or root.exists():
        raise ValueError("choose one logical CPU and a new scratch directory")
    tools["sources"](root)
    plain = "Notes on intervals"
    changed = "Proof of intervals"
    cases = ["paper","math","long","short"]
    text = {name:(root/name/"article.yu").read_text() for name in cases}
    answers={plain:{},changed:{}}
    rng=random.Random(155)
    out=csv.writer(sys.stdout,lineterminator="\n")
    out.writerow(["case","trial","engine","cache","wall_ns","cpu_ns","pages","paragraphs","sha256","stored","existing"])
    for k in range(rounds+1):
        rng.shuffle(cases)
        for name in cases:
            jobs=["off","cold","edit","same"]
            rng.shuffle(jobs)
            source=root/name/"article.yu"
            for kind in jobs:
                title=changed if k%2 and kind in ("edit","off") else plain
                source.write_text(text[name].replace(plain,title))
                # Same byte length and mtime on every edit.
                os.utime(source,(1800000000,1800000000))
                cache=root/"files"/name/(f"cold-{k}" if kind=="cold" else kind)
                os.environ["XDG_CACHE_HOME"]=str(cache)
                row=tools["sample"](root,name,"Yuami",kind,cli,k,answers[title])
                images=list(cache.rglob("*.yuc"))
                assert len(images)==int(kind!="off"), (name,k,kind,images)
                length=previous=0
                if images:
                    image=images[0]
                    length=image.stat().st_size
                    previous=int(image.stat().st_mtime_ns==10**18)
                    expect=kind=="same" or (kind=="edit" and reuse_edit)
                    assert bool(previous)==(expect and k>0), (name,k,kind,previous)
                    os.utime(image,ns=(10**18,10**18))
                out.writerow([*row,length,previous])
                sys.stdout.flush()
            if k and answers[plain][name]==answers[changed][name]:
                raise AssertionError(f"unchanged printed title for {name}")
    assert len(answers[changed])==len(cases)


if __name__=="__main__":
    main(Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve(strict=True),int(sys.argv[3]))
