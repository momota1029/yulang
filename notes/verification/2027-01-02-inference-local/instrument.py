"""Instrument a 73b18eea7c archive. No change to compiler sources in a worktree."""
from pathlib import Path
import sys

root = Path(sys.argv[1]).resolve(strict=True)
if any((p / ".git").exists() for p in (root, *root.parents)):
    raise ValueError("expected a private archive")
rows = root / "crates/yu-core/src/effect/nominal/syntax/script/rows"
candidate = "fn immediate_local(" in (rows / "graph.rs").read_text()
changes = {}


def edit(file, old, new):
    p = rows / (file + ".rs")
    s = changes.get(p) or p.read_text()
    assert s.count(old) == 1, (file, old, s.count(old))
    changes[p] = s.replace(old, new)


def enter(file, name, body):
    p = rows / (file + ".rs")
    s = changes.get(p) or p.read_text()
    start = "fn " + name + "("
    assert s.count(start) == 1, (file, name)
    at = s.index("{", s.index(start)) + 1
    changes[p] = s[:at] + "\n" + body + "\n" + s[at:]


# Hold both the root and occurrence. A reused Rc address cannot identify a body.
changes[rows.with_suffix(".rs")] = rows.with_suffix(".rs").read_text() + """
fn visit_id(n: &Node) -> usize {
    thread_local! {
        static NODES: std::cell::RefCell<HashMap<(Node, Node), usize>> = Default::default();
    }
    NODES.with(|m| {
        let mut m = m.borrow_mut();
        let id = m.len();
        *m.entry((n.ancestors().last().unwrap(), n.clone())).or_insert(id)
    })
}
"""
enter("source", "solve_component", """
    let ids = fs.iter().map(|f| visit_id(&f.body).to_string()).collect::<Vec<_>>().join(",");
    let mode = [schedule.shape_only, schedule.preview.is_some(), schedule.members_only,
        schedule.reentry.is_some(), !schedule.frozen.is_empty(), d.selections.is_some(),
        d.evidence.is_some(), schedule.requested, schedule.waiting]
        .into_iter().fold(0usize, |bits, b| 2 * bits + b as usize);
    let kind = match trial {
        recollect::Trial::Consume => "consume", recollect::Trial::Replaying => "replay",
        recollect::Trial::Preserve => "preserve", recollect::Trial::Failed => "failed",
    };
    eprintln!("C {ids} {} {mode} {kind}", lexical.is_some() as u8);
    let observed = (|| {""")
s = changes[rows / "source.rs"]
at = s.index("\n}", s.index("let observed = (|| {"))
changes[rows / "source.rs"] = s[:at] + """
    })();
    eprintln!("END {}", match &observed {
        Some(Ok(Component::Exported(_))) => "export",
        Some(Ok(Component::LocalLayouts)) => "layouts",
        Some(Err(_)) => "error",
        None => "stop",
    });
    observed""" + s[at:]

enter("source", "expr", 'eprintln!("E {} {:?}", visit_id(n), n.kind());')
enter("source/local", "local_functions", 'eprintln!("GROUP");')
enter("source/local", "probe_owners", 'eprintln!("OWNER");')
enter("source/local", "capture", 'eprintln!("NAME {}", self.params.contains_key(&name) as u8);'
      .replace("&name", "name" if candidate else "&name"))
edit("source/local", "            let mut members = ",
     '            eprintln!("TRY");\n            let mut members = ')
anchor = "            let Component::Exported(schemes) = solve_component("
edit("source/local", anchor, """
            eprintln!("L {} {} {} {} {} {}", scope.owner, scope.params.len(),
                scope.enclosing.len(), scope.inputs.len(), g.locals.len(), members.len());
""" + anchor)
# Cloned projections share this id but need not have equal constraints.
edit("graph", "pub(super) struct Graph {", """pub(super) struct Graph {
    census: CensusFamily,""")
changes[rows / "graph.rs"] += """
#[derive(Clone)]
struct CensusFamily(usize);
impl Default for CensusFamily {
    fn default() -> Self {
        use std::sync::atomic::{AtomicUsize, Ordering};
        static NEXT: AtomicUsize = AtomicUsize::new(1);
        Self(NEXT.fetch_add(1, Ordering::Relaxed))
    }
}
impl Graph {
    pub(super) fn visit_graph(&self, tag: &str) {
        eprintln!("G {tag} {} {} {} {} {} {}", self.census.0, self.ports.len(),
            self.pending.len(), self.probing as u8, self.decision_only as u8, self.operators.len());
    }

    pub(super) fn visit_plain(&self, p: Id) -> bool {
        !self.locals.contains_key(&p) && !self.signatures.contains_key(&p)
            && !self.computations.contains_key(&p)
    }
}
"""
for file, name in [("defaults", "solve_from"), ("graph", "solve_inner"),
                   ("graph", "prepare_shapes"), ("graph", "check_bounds"),
                   ("graph/sites", "snapshot"), ("graph", "finish_values_from"),
                   ("graph/operators", "resolve_operators")]:
    enter(file, name, f'self.visit_graph("{name}");')
enter("graph", "port", 'eprintln!("PORT");')
enter("graph", "row", 'eprintln!("ROW");')
enter("source/handler", "solve_in", 'g.visit_graph("solve_in");')
if candidate:
    edit("graph", "    pub(super) fn immediate_local(&self, port: Id) -> bool {", """
    pub(super) fn mixed_scope(&self) -> bool {
        !self.locals.is_empty() || !self.signatures.is_empty() || !self.computations.is_empty()
    }

    pub(super) fn immediate_local(&self, port: Id) -> bool {""")
    for spaces, tag in [(8, "SINGLE"), (16, "PLAIN")]:
        line = "\n" + spaces * " " + "let port = *self.params.get(name)?;"
        edit("source/immediate_rows", line, line + """
        if self.g.mixed_scope() && self.g.visit_plain(port) {
            eprintln!("TAG");
        }""".replace("TAG", tag))
else:
    for line, probe in [
        ("        if head.kind() != K::IdentifierExpression.into() || !self.g.immediate_locals() {",
         """        if head.kind() == K::IdentifierExpression.into() && !self.g.immediate_locals()
                && let Some(name) = bindings::single_name(head)
                && !matches!(name, "true" | "false")
                && let Some(&p) = self.params.get(name) && self.g.visit_plain(p) {
                eprintln!("SINGLE");
            }"""),
        ("                if !self.g.immediate_locals() || self.marker.is_some() {",
         """                if !self.g.immediate_locals() && self.marker.is_none()
                        && let Some(&p) = self.params.get(name) && self.g.visit_plain(p) {
                        eprintln!("PLAIN");
                    }"""),
    ]:
        edit("source/immediate_rows", line, probe + "\n" + line)

for path, contents in changes.items():
    path.write_text(contents)
