"""Insert observation hooks into a clean git archive only."""
from pathlib import Path
import sys

tree = Path(sys.argv[1]).resolve(strict=True)
if any((x / ".git").exists() for x in (tree, *tree.parents)):
    sys.exit("use git archive outside the worktree")
core = tree / "crates/yu-core"
s = core / "src/effect/nominal/syntax/script"
script = s.with_suffix(".rs")
rows = s / "rows.rs"
edits = {}


def replace(file, before, after):
    text = edits.get(file, file.read_text())
    if text.count(before) != 1:
        sys.exit(f"bad anchor {file}: {before}")
    edits[file] = text.replace(before, after)


def after(file, before, extra):
    replace(file, before, before + "\n" + extra)


after(s / "linked.rs", "        open.extend(methods);", """
        for (i, f) in open.iter().enumerate() {
            eprintln!("D {:p} {}", Rc::as_ptr(f), u8::from(i >= survey_functions));
        }""")
replace(s / "linked.rs", "        open.extend(methods);", """        let survey_functions = open.len();
        open.extend(methods);""")
# No synthetic lookups. Only successful global or canonical module reads.
after(script, "    ) -> Check<Option<(&Data, Option<&str>)>> {", """
        let result = self.survey_lookup(position, name, site);
        if let Ok(Some((data, _))) = &result { survey_read(data); }
        result
    }
    fn survey_lookup(&self, position: Option<usize>, name: &str, site: &Node)
        -> Check<Option<(&Data, Option<&str>)>> {""")
after(script, "let value = self.globals.get(key).or_else(|| self.bundled.imported(key));",
      "        if let Some(v) = value { survey_read(v); }")
edits[script] += """
fn survey_read(data: &Data) {
    if let Some(f) = data.row_definition() { eprintln!("G {:p}", Rc::as_ptr(f)); }
}
struct SurveyRoot;
impl SurveyRoot {
    fn start() -> Self { eprintln!("R"); Self }
}
impl Drop for SurveyRoot {
    fn drop(&mut self) { eprintln!("r"); }
}
"""
# Non-header statements only. No header collection or trailing class validation.
after(script, """            d.define_group(&mut group)?;
            if item.kind() == K::Manuscript {""",
      "                let _root = SurveyRoot::start();")
after(script, """                plan.start(i, &mut d.steps);
            }""", """
            let _root = matches!(item.kind(), K::OperatorChain | K::ForStatement
                | K::PostfixIfExpression | K::BindingStatement).then(SurveyRoot::start);""")
replace(script, "                if let Some(ready) = frontier.remove(&i) {",
        """                drop(_root);
                if let Some(ready) = frontier.remove(&i) {""")
# Lexical + late-discovered SCC dependencies. Components own nested helper costs.
after(rows, "        schedule.ids = ids;", """
        for (i, successors) in schedule.edges.iter().enumerate() {
            for j in successors {
                eprintln!("L {:p} {:p}", Rc::as_ptr(&group[i]), Rc::as_ptr(&group[*j]));
            }
        }""")
after(rows, "            if !schedule.changed {", """
                for (i, successors) in schedule.edges.iter().enumerate() {
                    for j in successors {
                        eprintln!("E {:p} {:p}", Rc::as_ptr(&group[i]), Rc::as_ptr(&group[*j]));
                    }
                }""")
replace(rows, "                    source::component(self, &members, schedule, &mut buffers)",
        """                    let ids: Vec<_> = members.iter().map(|&f| format!("{f:p}")).collect();
                    eprintln!("C {}", ids.join(" "));
                    let answer = source::component(self, &members, schedule, &mut buffers);
                    eprintln!("c {}", u8::from(matches!(answer, Some(Ok(_)))));
                    answer""")
# Schemes can be moved. Assign an independent number to each program cache.
after(s / "rows/opening_program.rs", "pub(super) struct Cache {",
      "    pub(super) survey_id: OnceLock<usize>,")
edits[rows] += """
impl Scheme {
    fn survey_id(&self) -> usize {
        use std::sync::atomic::{AtomicUsize, Ordering};
        static NEXT: AtomicUsize = AtomicUsize::new(1);
        *self.program.survey_id.get_or_init(|| NEXT.fetch_add(1, Ordering::Relaxed))
    }
}
"""
after(rows, """    fn open_target(
        &self,
        g: &mut Graph,
        preserve_boundary: bool,
        site: Option<&Node>,
        direct: usize,
    ) -> CallTarget {""", '        eprintln!("I {}", self.survey_id());')
replace(rows, "                        if let Some(preview) = &mut schedule.preview {",
        """                        eprintln!("W {:p} {}", *f, scheme.survey_id());
                        if let Some(preview) = &mut schedule.preview {""")
after(s / "rows/graph.rs", "    pub fn port(&mut self) -> Id {", '        eprintln!("P");')
after(s / "rows/source.rs", ") -> Option<Check<Component>> {",
      '    eprintln!("H {}", u8::from(lexical.is_some()));')
main = core / "examples/inference_work.rs"
assert not main.exists()
edits[main] = """
use std::{env, fs, path::PathBuf};
use yu_core::effect::nominal::syntax::Prelude;
fn main() {
    let lib = Prelude::standard().unwrap();
    let run = env::var_os("RUN_ENTRY").is_some();
    for path in env::args_os().skip(1).map(PathBuf::from) {
        let text = fs::read_to_string(&path).unwrap();
        eprintln!("X {}", path.file_stem().unwrap().to_str().unwrap());
        if run {
            lib.run_selected(text.into(), Some(&path), false, true, |_| {
                eprintln!("CALL");
                Ok(vec![])
            }).unwrap();
        } else {
            let (warnings, types) = lib.check_at(text.into(), Some(&path), false).unwrap();
            assert!(warnings.is_empty() && types.is_empty());
        }
        eprintln!("Z");
    }
}
"""
# Identify each actual read of a definition's inference slot, even when
# the client needs only its availability and never opens the scheme.
replace(s / "bindings.rs", "    pub inferred: std::cell::OnceCell<Arc<rows::Scheme>>,",
        "    pub inferred: SurveySlot,")
edits[s / "bindings.rs"] += """
#[derive(Default)]
pub(super) struct SurveySlot(std::cell::OnceCell<Arc<rows::Scheme>>);
impl SurveySlot {
    pub(super) fn get(&self) -> Option<&Arc<rows::Scheme>> {
        eprintln!("V {:p}", self);
        self.0.get()
    }
    pub(super) fn set(&self, value: Arc<rows::Scheme>) -> Result<(), Arc<rows::Scheme>> {
        self.0.set(value)
    }
}
"""
replace(s / "linked.rs", 'eprintln!("D {:p} {}", Rc::as_ptr(f),',
        'eprintln!("D {:p} {:p} {}", Rc::as_ptr(f), &f.inferred,')
after(s / "apply.rs", """    fn expand_call(
        &mut self,
        f: &Definition,
        mut local: Env,
        bound_at: BoundAt,
        site: &Node,
    ) -> Check<Data> {""", '        eprintln!("A {f:p}");')

for path, text in edits.items():
    path.write_text(text)
