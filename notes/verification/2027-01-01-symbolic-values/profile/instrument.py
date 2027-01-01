"""Trace caller locations in an unpacked 55d6e3df16 archive.

Keep the original line numbers. Each tracked wrapper records its own caller
and then calls an untracked helper containing the unmodified body, so calls
to Graph::port inside that body retain their immediate source locations.
"""

import sys
from pathlib import Path


def instrument(tree):
    if any((p / ".git").exists() for p in (tree, *tree.parents)):
        raise ValueError("use a disposable git archive outside all worktrees")
    core = tree / "crates/yu-core"
    main = core / "examples/inference_work.rs"
    if main.exists():
        raise FileExistsError(main)
    script = core / "src/effect/nominal/syntax/script"
    rows = script / "rows.rs"
    graph = script / "rows/graph.rs"
    sources = {}

    def change(path, key, replacement):
        if path not in sources:
            sources[path] = path.read_text(encoding="utf-8")
        text = sources[path]
        if text.count(key) != 1 or key.count("\n") != replacement.count("\n"):
            raise ValueError(f"unexpected anchor in {path}: {key!r}")
        sources[path] = text.replace(key, replacement)

    for name, tag in [("port", "P"), ("row", "R")]:
        sig = f"pub fn {name}(&mut self) -> Id {{"
        change(graph, sig, '#[track_caller] ' + sig
               + ' eprintln!("' + tag + ' {}",std::panic::Location::caller());')

    def wrap(path, sig, args, tag, detail=""):
        name = sig.split("fn ")[1].split("(")[0]
        prefix = "self." if "&mut self" in sig else "Self::"
        rename = sig[sig.index("fn "):].replace("fn " + name, "fn prf_" + name)
        fmt = tag + " {}" + (" {}" if detail else "")
        data = "std::panic::Location::caller()" + ("," + detail if detail else "")
        probe = f'eprintln!("{fmt}",{data}); let _wr = Observation; '
        call = f"{prefix}prf_{name}({args})"
        change(path, sig, "#[track_caller] " + sig + " " + probe + call + " } " + rename)

    wrap(graph, "pub fn literal(&mut self, x: Bound) -> Id {",
         "x", "L", "(x == Bound::NEVER) as u8")
    wrap(graph, "pub fn arrow(&mut self, input: Id, output: Id, latent: Id) -> Id {",
         "input, output, latent", "A")
    wrap(graph, "pub(super) fn number(&mut self, b: Base) -> Id {", "b", "Z")
    wrap(graph, "pub fn callable(&mut self, i: Id) -> Arrow {", "i", "K")
    wrap(graph, "pub fn forced_value(&mut self, input: Id) -> Id {", "input", "J")
    wrap(script / "rows/stored.rs", "pub(super) fn value(&mut self, g: &mut Graph, id: Id) -> Id {",
         "g,id", "V", "self.stored.is_some() as u8")
    wrap(rows, "fn named_input(g: &mut Graph, input: Id) -> Id {", "g,input", "N")
    wrap(rows, "fn start_output(g: &mut Graph, lower: Bound, arity: usize) -> Id {",
         "g,lower,arity", "O", "arity")
    wrap(rows, "fn materialize(g: &mut Graph, stage: graph::Arrow, block_document: bool, pos: bool) -> Id {",
         "g,stage,block_document,pos", "T", "pos as u8")

    # The address of a dropped scheme may be reused. Give each program cache
    # an identifier of its own, even when the program is never compiled.
    change(script / "rows/opening_program.rs", "pub(super) struct Cache {",
           "pub(super) struct Cache { pub(super) profile: OnceLock<usize>,")
    for sig in [
        "fn instantiate(&self, g: &mut Graph) -> Id {",
        "fn instantiate_at(&self, g: &mut Graph, site: Option<&Node>) -> Id {",
        "fn instantiate_target(&self, g: &mut Graph, site: Option<&Node>, direct: usize) -> CallTarget {",
        "fn open(&self, g: &mut Graph, preserve_boundary: bool, site: Option<&Node>) -> Id {",
    ]:
        change(rows, sig, "#[track_caller] " + sig)
    change(rows, "fn open_target(\n", (
        "#[track_caller] fn open_target(&self, g: &mut Graph, preserve_boundary: bool, "
        "site: Option<&Node>, direct: usize) -> CallTarget { "
        "static IDS: std::sync::atomic::AtomicUsize=std::sync::atomic::AtomicUsize::new(1); "
        "let key = self.program.profile.get_or_init(|| IDS.fetch_add(1, std::sync::atomic::Ordering::Relaxed)); "
        'eprintln!("I {} {} {}",std::panic::Location::caller(),key,direct); '
        "let _wr=Observation; self.profile_open_target(g,preserve_boundary,site,direct) } "
        "fn profile_open_target(\n"
    ))
    for key, tag in [
        ("relation.link(g, frame)", "span"),
        ("relation.compose(g, &mut instance)", "matched"),
        ("program.execute(g, &mut instance, row, direct)", "program"),
        ("instance.open_consumed(g, dom, row, cod, direct)", "consumed"),
        ("CallTarget::Value(instance.open(g, &self.ty, true))", "arrow"),
        ("CallTarget::Value(instance.open(g, ty, true)),", "nonarrow"),
        ("CallTarget::Value(t.instantiate(g, &mut instance, ty)),", "template"),
    ]:
        sep = "," if key.endswith(",") else ""
        change(rows, key, '{ eprintln!("M ' + tag + '"); ' + key.rstrip(",") + ' }' + sep)

    source = script / "rows/source.rs"
    change(source, ") -> Option<Check<Component>> {",
           ') -> Option<Check<Component>> { eprintln!("C {} {}",site(fs[0]),lexical.is_some() as u8); let _cc=Observation;')
    change(source, "    Some(Ok(\n        schemes.map_or",
           '    eprintln!("U {}", schemes.is_some() as u8); Some(Ok(\n        schemes.map_or')
    change(script / "rows/source/handler.rs", "g.plan_constructions(d, None);",
           'g.plan_constructions(d, None); eprintln!("B"); let _body = Observation;')
    solve = "pub(super) fn solve_inner(&mut self, prefix: Option<&mut ShapeWork>) -> Option<bool> {"
    change(graph, solve, solve + ' eprintln!("S"); let _sol = Observation;')

    sources[rows] += """
struct Observation;
impl Drop for Observation {
    fn drop(&mut self) { eprintln!("E"); }
}
fn site(f: &Definition) -> usize {
    thread_local! {
        static NODES: std::cell::RefCell<HashMap<Node, usize>> = Default::default();
    }
    NODES.with(|m| {
        let mut m = m.borrow_mut();
        let i = m.len();
        *m.entry(f.body.clone()).or_insert(i)
    })
}
"""
    sources[main] = """
use std::{env, fs, path::PathBuf};
use yu_core::effect::nominal::syntax::Prelude;
fn main() {
    let lib = Prelude::standard().unwrap();
    for path in env::args_os().skip(1).map(PathBuf::from) {
        let text = fs::read_to_string(&path).unwrap();
        eprintln!("X {}", path.file_stem().unwrap().to_str().unwrap());
        let checked = lib.check_at(text.into(), Some(&path), false).unwrap();
        println!("{:?} {checked:?}", path.display());
        eprintln!("E");
    }
}
"""
    return sources


if __name__ == "__main__":
    for path, text in instrument(Path(sys.argv[1]).resolve(strict=True)).items():
        path.write_text(text, encoding="utf-8")
