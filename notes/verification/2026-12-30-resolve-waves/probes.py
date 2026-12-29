"""Instrument only a temporary checkout. Attribute probes to the active SCC."""
from pathlib import Path
import sys

root = Path(sys.argv[1]) / "crates/yu-core/src/effect/nominal/syntax"
base = root / "script" / "rows"
token = "crate::effect::nominal::syntax::script::SolveWork"

def patch(path, changes):
    src = path.read_text()
    for prev,post in changes:
        assert src.count(prev) == 1, prev
        src = src.replace(prev,post)
    path.write_text(src)

p = base / "source.rs"
text = p.read_text()
pos = text.index("let mut locals",text.index("fn solve_component("))
p.write_text(text[:pos]+f"let _owner = {token}::component(&fs[0].body);\n    "+text[pos:])
patch(base/"source/handler.rs",[
    ("    g.release_methods();\n    g.solve()\n}",f"""    g.release_methods();
    let _measure = {token}::phase("final",g.work_counts(),[0,0,0,0,positions.len(),0],vec![]);
    g.solve()
}}"""),
    ("        let mut solved = g.probe();",f"""        let mut keys = Vec::new();
        let mut names = 0;
        let mut indexed = 0;
        let mut receivers = 0;
        for dot in &dots {{
            if dot.index.is_some() {{indexed+=1;}}
            if let Field::Name(name) = &dot.key {{
                names+=1;
                receivers+=usize::from(receivers::possible(d, &dot.node,name));
                if keys.len()<8 {{keys.push(name.to_string());}}
            }}
        }}
        let measure = {token}::phase("probe",g.work_counts(),[dots.len(),names,indexed,receivers,positions.len(),reads.len()],keys);
        let mut solved = g.probe();"""),
    ("        match solved.solve() {", """        let result = solved.solve();
        drop(measure);
        match result {""")])
p = base / "graph.rs"
p.write_text(p.read_text()+"""
impl Graph {
    pub(super) fn work_counts(&self) -> [usize; 11] {
        [self.ports.len(), self.pending.len(), self.products.len(), self.lists.len(),
         self.pending_infix.len(), self.pending_calls.len(), self.defaults.len(),
         self.operators.len(), self.indexed_writes.len(), self.elements.len(),self.covariant_joins.len()]
    }
}
""")
p = root/"script.rs"
mark = "let mut script = Script::new(code, d.steps, d.publish)"
patch(p, [(mark,"SolveWork::dump();\n        "+mark)])
p.write_text(p.read_text()+r"""
std::thread_local! {
    static SOLVE_LOG: std::cell::RefCell<SolveData> = Default::default();
}
struct SolveWork {
    i: usize,
    started: std::time::Instant,
}
struct SolveEntry {
    node: Option<Node>,
    phase: &'static str,
    g: [usize;11],
    d: [usize;6],
    keys: Vec<String>,
    ns: u128,
}
#[derive(Default)]
struct SolveData {
    stack: Vec<usize>,
    entries: Vec<SolveEntry>,
}
impl SolveWork {
    fn component(site: &Node) -> Self {
        let i = SOLVE_LOG.with_borrow_mut(|log| {
            let i = log.entries.len();
            log.stack.push(i);
            log.entries.push(SolveEntry {node:Some(site.clone()), phase:"scc",g:[0;11],d:[0;6],keys:vec![],ns:0});
            i
        });
        Self {i,started:std::time::Instant::now()}
    }
    fn phase(phase:&'static str,g:[usize;11], d:[usize;6], keys:Vec<String>) -> Self {
        let i = SOLVE_LOG.with_borrow_mut(|log| {
            let i = log.entries.len();
            let node = log.stack.last().and_then(|&id|log.entries[id].node.clone());
            log.entries.push(SolveEntry{node,phase,g,d,keys,ns:0});
            i
        });
        Self { i, started:std::time::Instant::now() }
    }
    fn dump() {
        use std::fmt::Write;
        SOLVE_LOG.with_borrow_mut(|log| {
            assert!(log.stack.is_empty());
            let mut text = String::new();
            for e in log.entries.drain(..) {
                let (start,end,sample) = match e.node {
                    None => (0,0,"-".into()),
                    Some(n) => {
                        let r = n.text_range();
                        let sample=n.text().to_string().bytes().take(24).map(|b|format!("{b:02x}")).collect::<String>();
                        (u32::from(r.start()),u32::from(r.end()),sample)
                    }
                };
                write!(text,"solve_work {} {start} {end} {} {sample}",e.phase,e.ns).unwrap();
                for count in e.g.iter().chain(&e.d) {write!(text," {count}").unwrap();}
                writeln!(text," {}",e.keys.join("/")).unwrap();
            }
            eprint!("{text}");
        });
    }
}
impl Drop for SolveWork {
    fn drop(&mut self) {
        let ns = self.started.elapsed().as_nanos();
        SOLVE_LOG.with_borrow_mut(|log| {
            log.entries[self.i].ns=ns;
            if log.entries[self.i].phase=="scc" { assert_eq!(log.stack.pop(),Some(self.i)); }
        });
    }
}
""")
