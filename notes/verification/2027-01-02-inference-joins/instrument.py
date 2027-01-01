"""Extend the 43-input co-occurrence observer in the same disposable archive."""
from pathlib import Path
from runpy import run_path

here = Path(__file__).resolve().parent
base = here.with_name("2027-01-02-inference-cooccurrence")
previous = run_path(str(base / "instrument.py"))
rows, probe, script, replace = (previous[k] for k in ("rows", "probe", "script", "replace"))
transport = script / "rows/graph/representations/transport.rs"


def before(path, key, code):
    replace(path, key, code + "\n        " + key)


before(rows, "let result = self.counted_open_target(g, preserve_boundary, site, direct);",
       'eprintln!("J begin {}", site.is_some() as u8);')
before(rows, "let value = |key: &Id| match offsets {",
       'eprintln!("J values {:?}", instance.values.iter().collect::<Vec<_>>());')
before(rows, "program.execute(g, &mut instance, row, direct)",
       'eprintln!("J program");')
before(rows, "if lower == Bound::NEVER {\n            g.flow(from, id);",
       'eprintln!("J output {from} {id} {arity} {}", (lower == Bound::NEVER) as u8);')
before(transport, "if !names.is_empty() {\n            self.dispatch.edit().links.push((\n"
       "                site.clone(),\n                Links {\n                    root: root.unwrap_or",
       'eprintln!("J links {:?} {:?}", names, bindings.inputs);')
before(probe, 'eprintln!(\n        "Y {event}',
       '''if event == "open" && positions.shared() && s.probe_guard().is_some() {
        let mut groups = BTreeMap::<_, Vec<Id>>::new();
        for (i, slots) in &positions.positive {
            if positions.inputs.contains(i) && !positions.excluded.contains(i) {
                groups.entry(slots).or_default().push(*i);
            }
        }
        for (slots, keys) in groups {
            if keys.len() > 1 {
                eprintln!("J group {keys:?} {slots:?}");
            }
        }
        eprintln!("J ty {:?}", s.ty);
    }''')

# Check how often repeated operator roles can actually use the saved SCC order.
inputs = script / "rows/graph/operators/inputs.rs"
key = "inputs.collect(g, roots, g.operators.len() > 1);"
if key not in inputs.read_text():
    key = "inputs.collect(g, roots, keep_order);"
replace(inputs, key, key + '''
        eprintln!("J order {} {} {}", g.operators.len(),
                  sharing::repeated(&g.operators) as u8, inputs.order.len());''')
key = "pub fn group(&mut self, g: &Graph) {"
replace(inputs, key, key + '\n        eprintln!("J use {}", self.order.len());')
