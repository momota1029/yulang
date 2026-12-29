"""Count visits to links in an isolated executable, one row per slot and length."""
from pathlib import Path
import sys

root = Path(sys.argv[1]) / "crates/yu-core/src/recursive/branch/vm"
path = root / "lists/walk.rs"
src = path.read_text()
def patch(key, replacement, count=1):
    global src
    assert src.count(key)==count, key
    src=src.replace(key,replacement)
patch("return cursor.at(xs, i);","return cursor.at(slot, xs, i);")
patch("self.walks.entry(slot).or_default().at(xs, i)","self.walks.entry(slot).or_default().at(slot, xs, i)")
patch("fn at(&mut self, xs: &List", "fn at(&mut self, slot: usize, xs: &List")
patch("let (mut node, mut offset) = if resume {", """let mut measure = Stats::new(slot, xs, if resume { "more" } else { "start" }, i);
        let (mut node, mut offset) = if resume {""")
patch("match node.as_ref() {", """measure.links += 1;
            match node.as_ref() {""")
patch("self.pending.clear();\n                        offset -= s.base;", """measure.skips += 1;
                        self.pending.clear();
                        offset -= s.base;""")
patch("return entry.leaf.upgrade()?.read(entry.offset);", """drop(Stats::new(slot, xs, "hit", i));
            return entry.leaf.upgrade()?.read(entry.offset);""")
patch("let (leaf, offset) = xs.seek(i)?;", """let _read = Stats::new(slot, xs, "seek", i);
        let (leaf, offset) = xs.seek(i)?;""",2)
src += r"""
#[derive(Default)]
struct Totals {
    rows: FxHashMap<(usize, usize, u32, &'static str), [usize; 6]>,
}
impl Drop for Totals {
    fn drop(&mut self) {
        for ((slot, len, height, key), [n, first, min, max, visits, skips]) in &self.rows {
            eprintln!("reads\t{slot}\t{len}\t{height}\t{key}\t{n}\t{first}\t{min}\t{max}\t{visits}\t{skips}");
        }
    }
}
thread_local! { static COUNTS: std::cell::RefCell<Totals> = Default::default(); }
struct Stats {
    slot: usize, len: usize, height: u32, key: &'static str, index: usize, links: usize, skips: usize,
}
impl Stats {
    fn new(slot: usize, xs: &List, key: &'static str, index: usize) -> Self {
        Self { slot, len: xs.len(), height: xs.height(), key, index, links: 0, skips: 0 }
    }
}
impl Drop for Stats {
    fn drop(&mut self) {
        COUNTS.with_borrow_mut(|c| {
            let row = c.rows.entry((self.slot,self.len,self.height,self.key))
                .or_insert([0, self.index, self.index, self.index, 0, 0]);
            row[0] += 1;
            row[2] = row[2].min(self.index);
            row[3] = row[3].max(self.index);
            row[4] += self.links;
            row[5] += self.skips;
        });
    }
}
"""
path.write_text(src)
