"""Collect probe reasons and visits to named dots in a disposable archive."""
from pathlib import Path
import sys
tree = Path(sys.argv[1]).resolve()
assert not any((p / ".git").exists() for p in (tree, *tree.parents))
root = tree / "crates/yu-core"
rows = root / "src/effect/nominal/syntax/script/rows"
handler = rows / "source/handler.rs"

def edit(path, needle, new):
    code = path.read_text()
    assert code.count(needle) == 1, (path, needle)
    path.write_text(code.replace(needle, new))

main = root / "examples/inference_work.rs"
edit(main, "let mut cut = None;", '''let mut cut = None;
        eprintln!("CASE {}", path.file_stem().unwrap().to_str().unwrap());''')
edit(main, "let work = take_inference_work();", '''eprintln!("REST");
            let work = take_inference_work();''')
for path, name in [(rows/"graph.rs", "pub fn probe("), (rows/"graph/sites.rs","pub(in super::super) fn decision_probe("), (rows/"graph/sites.rs","pub(in super::super) fn snapshot(")]:
    edit(path, name, "#[track_caller]\n    "+name)
for name, label in [("snapshot","S"), ("decision_probe","P")]:
    key = "fn "+name+"(&mut self) -> Self {"
    edit(rows/"graph/sites.rs",key,key+'''
        let loc = std::panic::Location::caller();
        eprintln!("'''+label+''' {} {} {}", loc.file(),loc.line(),self.work_ports());''')

key = "let mut chain = companion_chain::Attempt::default();"
edit(handler, key, key+'''
    thread_local! { static NEXT: std::cell::Cell<usize> = const { std::cell::Cell::new(0) }; }
    let visit = NEXT.get();
    NEXT.set(visit+1);
    let mut pass = 0;
''')
key = 'let mut solved = g.decision_probe();'
edit(handler, key, '''
        pass += 1;
        eprintln!("W {visit} {pass} {} {} {} {} {}", g.work_ports(), dots.len(), reads.len(), positions.len(),g.pending_infix.len());
        let mut pre = std::collections::HashMap::new();
        for dot in &dots {
            if let Field::Name(_) = &dot.key && dot.index.is_none() && !g.field_writes.contains(&dot.result) {
                let owner = g.declared_owner(dot.value).map(str::to_owned);
                let head = d.interfaces.as_ref().and_then(|all| g.companion(dot.value, all)).map(std::ptr::from_ref);
                pre.insert(dot.result,(owner, head));
                eprintln!("D {visit} {pass} {}", dot.result);
            }
        }
        '''+key)
key = '''&& (d.bundled.defining_scope(owner, &dot.node)
                    || schedule.candidate(method).is_some())
            {'''
edit(handler, key, key+'''
                let matched = pre.get(&dot.result).is_some_and(|(a,_)| a.as_deref()==Some(owner));
                eprintln!("N {visit} {pass} {} {}",dot.result,matched as u8);''')
key = 'companions.push((dot.result, scheme));'
edit(handler, key, key+'''
                let matched = pre.get(&dot.result).is_some_and(|(_,a)| *a==facts.companion(dot.value,all).map(std::ptr::from_ref));
                eprintln!("C {visit} {pass} {} {}",dot.result,matched as u8);''')
