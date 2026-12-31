"""Insert counters in a disposable git archive for the mixed report."""
from pathlib import Path

root = Path("crates/yu-core/src")
script = root / "effect/nominal/syntax/script"


def before(file, marker, code):
    src = file.read_text()
    assert src.count(marker) == 1, (file, marker)
    file.write_text(src.replace(marker, code + "\n" + marker))


with (root / "lib.rs").open("a") as f:
    f.write("""
pub(crate) mod cost {
    struct Totals(std::cell::Cell<[usize; 4]>);
    impl Drop for Totals {
        fn drop(&mut self) {
            let [n,p,c,f] = self.0.get();
            eprintln!("waves {n} ports {p} calls {c} patterns {f}");
        }
    }
    thread_local! {
        static COUNT: Totals = const { Totals(std::cell::Cell::new([0; 4])) };
    }
    pub fn add(i:usize, n:usize) {
        COUNT.with(|c| { let mut a=c.0.get(); a[i]+=n; c.0.set(a); });
    }
}
""")

before(script / "rows/graph.rs", "    pub fn probe(&mut self) -> Self {",
       "    pub(super) fn charge(&self) { crate::cost::add(0, 1); crate::cost::add(1, self.ports.len()); }")
before(script / "rows/source/handler.rs", "        let mut solved = g.probe();", "        g.charge();")
dag = script / "apply/dag.rs"
new = "struct Parameters {" in dag.read_text()
before(dag, "        let parameters = d" if new else "        // Tuple data can itself be a DAG.",
       "        crate::cost::add(2, 1);")
before(dag, "        let parameter = effective.open(node)?;", "crate::cost::add(3, 1);")
