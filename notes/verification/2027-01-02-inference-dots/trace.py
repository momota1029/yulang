"""Install scoped timing and a separate structural trace in a private source archive."""
from pathlib import Path
import sys

root = Path(sys.argv[1]).resolve(strict=True)
if any((p / ".git").exists() for p in (root, *root.parents)):
    raise ValueError("expected a private archive")
src = root / "crates/yu-core/src"
rows = src / "effect/nominal/syntax/script/rows"
(src / "dot_spans.rs").write_bytes(Path(__file__).with_name("spans.rs").read_bytes())
with (src / "lib.rs").open("a") as f:
    f.write("\npub mod dot_spans;\n")


def change(file, old, new):
    path = file if isinstance(file, Path) else rows / (file + ".rs")
    s = path.read_text()
    assert s.count(old) == 1, (path, old, s.count(old))
    path.write_text(s.replace(old, new))


def top(file, name, tag, size="self.ports.len()", extra=""):
    s = (rows / (file + ".rs")).read_text()
    k = 'fn ' + name + '('
    assert s.count(k) == 1, k
    i = s.index(k)
    old = s[i:s.index("{", i)+1]
    change(file, old, old + f'\n    let _span = crate::dot_spans::enter("{tag}", {size});\n' + extra)


probe = Path(sys.argv[2]) / "probe.rs"
probe.write_bytes((root / "notes/verification/2026-12-31-main-inference/probe.rs").read_bytes())
change(probe, '    if mode == "--check" {', '''
    if mode == "--trace" {
        for pass in 0..=4 {
            for input in &inputs {
                for (file, text) in &input.files {
                    let name = file.file_stem().unwrap().to_str().unwrap();
                    eprintln!("CASE {pass} {name}");
                    yu_core::dot_spans::reset(pass == 0, cpu);
                    let start = cpu();
                    let checked = lib.check_at(text.clone(), Some(file), false).unwrap();
                    let elapsed = cpu() - start;
                    yu_core::dot_spans::emit();
                    eprintln!("DONE {elapsed}");
                    if pass == 0 { println!("{file:?} {checked:?}"); }
                }
            }
        }
        return;
    }
    if mode == "--check" {''')

h = 'source/handler'
# Before editing handler.rs, mark the actual dispatch arms at the fixed revision.
sites = {
    1874:'demand', 1903:'product', 1947:'positional', 1995:'reference',
    2007:'declared', 2036:'keyed', 2046:'nominal', 2061:'companion',
    2075:'debug', 2083:'throw', 2143:'format', 2151:'open', 2193:'index', 2229:'fold', 2266:'arithmetic',
    2311:'write', 2330:'demand', 2401:'effect',
}
path = rows / (h + '.rs')
lines = path.read_text().splitlines(True)
for n, kind in sites.items():
    lines[n-1] = ('if crate::dot_spans::detail() { eprintln!("PICK ' + kind
                  + ' {} {}", dot.result, dot.value); }\n' + lines[n-1])
path.write_text("".join(lines))

change("graph", "pub(super) struct Graph {", """pub(super) struct Graph {
    pub(super) dot_id: crate::dot_spans::Family,""")
with (rows / "graph.rs").open("a") as f:
    f.write("""
impl Graph {
    pub(super) fn dot_size(&self) -> usize { self.ports.len() }
    pub(super) fn dot_report(&self) {
        let edges = self.pending.iter().map(|(a,b)|format!("{a}:{b}")).collect::<Vec<_>>();
        eprintln!("SOLVE {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} /{}",
            self.dot_id.0, self.probing as u8, self.decision_only as u8,
            self.defaults.len(), self.pending_calls.len(), self.indexed_writes.len(),
            self.elements.len(), self.operators.len(), self.comparisons.len(), self.products.len(),
            self.shared.values.len(), self.has_top as u8, self.casts.is_some() as u8,
            self.spreads.len(), self.pending_reads.len(), self.pending.len(), edges.join(","));
    }
}
""")
change(h, '        let mut solved = g.decision_probe();', '''
        if crate::dot_spans::detail() {
            eprintln!("WAVE {} {} {} {} {} {}", g.dot_id.0, g.dot_size(), dots.len(),
                positions.len(), reads.len(), g.pending_infix.len());
            for dot in &dots {
                let key = match &dot.key {Field::Name(n)=> n.as_str(), Field::Index(_) => "#"};
                eprintln!("DOT {} {} {} {} {} {} {}", dot.result, dot.value, dot.index.is_some() as u8,
                    g.field_writes.contains(&dot.result) as u8, g.has_product(dot.value) as u8,
                    g.declared_owner(dot.value).is_some() as u8, key.escape_debug());
            }
        }
        let mut solved = g.decision_probe();''')
change(h, '        match cut.solve(&mut solved, g) {', '''
        let answer = cut.solve(&mut solved, g);
        if crate::dot_spans::detail() { eprintln!("ANSWER {:?}", answer); }
        match answer {''')
change(h, '    if (!finished && !finish_graph(g, &positions)?)', '''
    if crate::dot_spans::detail() {eprintln!("LAST {} {}",g.dot_id.0,finished as u8);}
    if (!finished && !finish_graph(g, &positions)?)''')
top(h, "solve_in", "frame", "g.dot_size()")
top("defaults", "solve_from", "solve", "self.dot_size()",
    'if crate::dot_spans::detail() { self.dot_report(); }')
top("graph/sites","decision_probe","copy")
top("graph/sites","snapshot","snapshot")
top("graph/envelope","build","model","g.ports.len()")
top("graph/joins","prepare_literals","literals")
top("graph","solve_inner","inner")
top("graph","align_with_cut","align")
top("graph","expand_shapes","expand")
top("graph","finish_values_from","values")
top("graph/projections","field_inputs","inputs")

change("graph", "        let mut expanded = Expansion::new(self, shapes);", """
        if crate::dot_spans::detail() {
            let colors = (0..shapes.len()).map(|i|shapes.representative(i).to_string()).collect::<Vec<_>>();
            eprintln!("COLORS {} {} /{}", self.dot_id.0, self.pending.len(), colors.join(","));
        }
        let mut expanded = Expansion::new(self, shapes);""")
change("graph", "                    width.align(self, s, t, fields, &mut expanded)?;", """
                    let old = self.pending.len();
                    width.align(self, s, t, fields, &mut expanded)?;
                    if crate::dot_spans::detail() { eprintln!("WIDTH {} {} {}",s,t,self.pending.len()-old); }""")
top("graph/default_shapes","solve_cut_from","cut")
top("graph/default_shapes","solve_continuation","continuation")
change(h + "/fields", '    let mut inputs = g.field_inputs()?;', '''
    if crate::dot_spans::detail() {
        eprintln!("TRY {} {} {}",dots.len(), dots.first().is_some_and(|dot|dot.read_name(g,schedule).is_none()) as u8,
            dots.first().is_some_and(|dot|g.declared_owner(dot.value).is_some()) as u8);
    }
    let mut inputs = g.field_inputs()?;
    if crate::dot_spans::detail() {eprintln!("INDEXED");}''')
