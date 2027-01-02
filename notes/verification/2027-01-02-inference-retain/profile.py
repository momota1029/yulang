"""Add destructive postmortem measurements only to a disposable archive."""
from pathlib import Path
import shutil
import sys

root=Path(sys.argv[1]).resolve(strict=True)
assert not any((p/".git").exists() for p in (root,*root.parents))
here=Path(__file__).resolve().parent
script=root/"crates/yu-core/src/effect/nominal/syntax/script"
rows=script/"rows"
cp=rows/"checkpoint"


def extend(p,text):
    with p.open("a") as f:
        f.write("\n"+text+"\n")


(cp/"study").mkdir()
shutil.copyfile(here/"profile.rs",cp/"study/profile.rs")
extend(cp/"study.rs","mod profile;\npub(super) fn probe(b:Rc<Book>, r:bool,l:fn()->u64,e:fn(&'static str,u64)) {profile::release(b,r,l,e)}")
extend(cp/"bundled.rs", """
pub fn release_history(reverse:bool,live:fn()->u64,emit:fn(&'static str,u64)){
    let b=RECENT.with_borrow(|v| v.first().unwrap().1.history.take().unwrap());
    study::probe(b,reverse,live,emit);
}""")
for path,name in [(rows/"checkpoint.rs","bundled"),(script/"rows.rs","checkpoint"),(script.with_suffix(".rs"),"rows")]:
    extend(path,f"pub use {name}::release_history;")
