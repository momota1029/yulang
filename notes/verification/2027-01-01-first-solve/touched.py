"""Track mutable accesses to each copied Port prefix in a disposable instrumented build."""
from pathlib import Path
import sys

tree = Path(sys.argv[1]).resolve()
assert not any((p / ".git").exists() for p in (tree, *tree.parents))
root = tree / "crates/yu-core"
ports = root / "src/effect/nominal/syntax/script/rows/graph/ports.rs"
lib = root / "src/lib.rs"
lib.write_text(lib.read_text().replace("[usize; 9]", "[usize; 14]").replace("[0; 9]", "[0; 14]"))
code = ports.read_text()


def edit(old, new):
    global code
    assert code.count(old) == 1, old
    code = code.replace(old, new)


edit("    spare: Option<Spares<T>>,", "    touched: Vec<u8>,\n    spare: Option<Spares<T>>,")
edit("            spare: None,", "            touched: vec![], spare: None,")
edit("            spare: self.spare.clone(),", "            touched: vec![], spare: self.spare.clone(),")
edit("""impl Clone for Buffer<super::Port> {
    fn clone(&self) -> Self {
        self.duplicate()
""", """impl Clone for Buffer<super::Port> {
    fn clone(&self) -> Self {
        let mut copy = self.duplicate();
        copy.touched.resize(self.values.len(), 0);
        copy
""")
edit("            SiteTable::Local(b) => b.values.clear(),",
     "            SiteTable::Local(b) => { b.values.clear(); b.touched.clear() },")
edit("                Some(unique) => unique.values.clear(),",
     "                Some(unique) => { unique.values.clear(); unique.touched.clear() },")
edit("        &mut self.0.edit().values", """        let b = self.0.edit();
        if !b.touched.is_empty() {
            crate::work_count(13, b.touched.len());
            for i in 0..b.touched.len() {
                b.touch(i);
            }
        }
        &mut b.values""")
code += """
impl<T> Buffer<T> {
    fn touch(&mut self, i: usize) {
        if i >= self.touched.len() || self.touched[i] & 1 != 0 {
            return;
        }
        for (k, n) in [1usize, 8, 32, 128].into_iter().enumerate() {
            let start = i / n * n;
            if self.touched[start] & (1 << k) == 0 {
                self.touched[start] |= 1 << k;
                crate::work_count(9 + k, n.min(self.touched.len() - start));
            }
        }
    }
}

impl Ports<super::Port> {
    pub(super) fn push(&mut self, x: super::Port) {
        self.0.edit().values.push(x);
    }

    pub(super) fn truncate(&mut self, n: usize) {
        let b = self.0.edit();
        b.values.truncate(n);
        // Keep the complete bitmap so that group lengths stay unchanged.
    }
}

impl std::ops::Index<usize> for Ports<super::Port> {
    type Output = super::Port;
    fn index(&self, i: usize) -> &super::Port {
        &self.0.values[i]
    }
}

impl std::ops::IndexMut<usize> for Ports<super::Port> {
    fn index_mut(&mut self, i: usize) -> &mut super::Port {
        let b = self.0.edit();
        b.touch(i);
        &mut b.values[i]
    }
}
"""
ports.write_text(code)
