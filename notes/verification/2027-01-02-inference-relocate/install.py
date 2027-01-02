"""Apply after the preceding experiment's install.py to a disposable archive."""

import shutil
import sys
from pathlib import Path

here = Path(__file__).resolve().parent
root = Path(sys.argv[1]).resolve(strict=True)
assert not any((p / ".git").exists() for p in (root, *root.parents))
s = root / "crates/yu-core/src/effect/nominal/syntax/script"


def before(file, anchor, addition):
    target = s / file
    old = target.read_text()
    assert old.count(anchor) == 1, (file, anchor)
    target.write_text(old.replace(anchor, addition + "\n" + anchor))


def add(file, code):
    with (s / file).open("a") as out:
        out.write("\n" + code + "\n")


shutil.copyfile(here / "relocate.rs", s / "relocate.rs")
(s / "relocate").mkdir(exist_ok=True)
for file in ("encode.rs", "handler.rs", "list.rs", "ambient.rs"):
    shutil.copyfile(here / file, s / "relocate" / file)
before("../script.rs", "mod probe;", "mod relocate;")
before(
    "apply/dag.rs", "    check_only: bool,", "    pub(in super::super) serial:usize,"
)
before(
    "apply/dag.rs",
    "                check_only: check,",
    "                serial:relocate::driver(),",
)
before(
    "probe.rs",
    "            r.before = state(d);",
    """            relocate::begin(d,local,site,r.body,r.layout,r.numbers,r.flags,r.depth,r.site);""",
)
before(
    "probe.rs",
    "            let after = state(d);",
    "            relocate::finish(d,v,r.id,r.route);",
)
before("probe.rs", "        LOG.set(Log::default())", "        relocate::reset();")
before(
    "weak.rs",
    "        let anchor = *self.positions[key].first.get_or_insert(slot);",
    "        if self.positions[key].first.is_none(){relocate::first_use();}",
)
before(
    "flow.rs",
    "        self.labels[id].exits.push(self.steps.len());",
    "        relocate::exit(id);",
)
before(
    "lists.rs", "        writer.cast = Some(target);", "        relocate::cast(i,pc);"
)
add(
    "weak.rs",
    """impl Groups {
    pub(super) fn relocate_counts(&self)->[usize;3] {
        [self.paths.len(),self.positions.len(),self.cast_sources.len()]
    }
}""",
)
add(
    "arrays.rs",
    """impl Uses {
    pub(super) fn relocate_counts(&self)->[usize;2]{ [self.arrays.len(),self.lists.len()] }
}""",
)
add(
    "layout.rs",
    """impl Layouts {
    pub(super) fn relocate_counts(&self)->[usize;4] {
        [self.slots.len(),self.lists.len(),self.scalars.len(),self.jobs.len()]
    }
}""",
)
add(
    "effects/ports.rs",
    """impl Driver<'_>{
    pub(in super::super) fn relocation_edge_count(&self)->usize {
        self.effects.ports.edges.len()
    }
    pub(in super::super) fn relocation_edges(&self, start:usize)->impl Iterator<Item=(&'static str,usize)>+'_ {
        self.effects.ports.edges[start..].iter().flat_map(|&(a,b)|[a,b]).map(|p|match p{
            Pin::Slot(i)=>("slot",i),Pin::Packet(i)=>("packet",i),Pin::Center(i)=>("center",i)
        })
    }
    pub(in super::super) fn relocation_side(&self)->[usize;13]{
        let [a,b,c]=self.weak.relocate_counts();
        let [d,e]=self.arrays.relocate_counts();
        let [f,g,h,i]=self.layouts.relocate_counts();
        [a,b,c,d,e,f,g,h,i,self.effects.routes.len(),self.effects.ports.count,self.effects.crossings,self.effects.next_local]
    }
}""",
)

add(
    "../../../../recursive/branch/vm/lists/dense.rs",
    """impl Kernel {
    pub(crate) fn relocation_parts(&self) -> (Dense, Base) { (self.op, self.base) }
}""",
)
