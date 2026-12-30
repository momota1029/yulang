"""Install temporary counters in an isolated tree, or summarize a test log."""
import ast
from pathlib import Path
import sys


def instrument(tree):
    script = tree / "crates/yu-core/src/effect/nominal/syntax/script"
    rows = script / "rows"
    handler = rows / "source/handler.rs"
    text = handler.read_text()
    probe = "let mut solved = g.probe();"
    final = "g.release_methods();"
    assert text.count(probe) == text.count(final) == 1
    text = text.replace(probe, """let ready = dots.iter().any(|dot| {
            matches!(&dot.key, Field::Name(name) if fields::Declared::read(d,g,dot,name).is_some())
        });
        eprintln!("PROBE {} {} {}",g.trace_count(),dots.len(),u8::from(ready));
        """ + probe)
    handler.write_text(text.replace(final, """eprintln!("FINAL {}",g.trace_count());
    """ + final))
    with (rows / "graph.rs").open("a") as out:
        out.write("""
impl Graph {
    pub(super) fn trace_count(&self) -> usize {self.ports.len()}
}
""")
    with (rows / "source/handler/roles/tests.rs").open("a") as out:
        out.write(r"""
#[test]
fn audit_graph_traffic_2026() {
    let lib = Prelude::standard().unwrap();
    for path in std::env::var("YU_WAVE_CHECK").unwrap().split(':') {
        eprintln!("\nCASE {path}");
        let text = std::fs::read_to_string(path).unwrap();
        lib.inspect_at(text.into(), Some(std::path::Path::new(path))).unwrap();
    }
}
""")
    with (script / 'rows.rs').open('a') as out:
        out.write("""
impl Scheme {
    pub(super) fn inventory_fields(&self) -> [bool; 7] {
        [
            self.dispatch.is_some(),
            self.dispatch.as_ref().is_some_and(|b| b.inventory_links()),
            self.forwarding.is_some(),
            self.stored.is_some() || self.captures.is_some() || self.saved.is_some() || !self.weak_names.is_empty(),
            self.template.is_some(),
            !self.orders.is_empty() || !self.arithmetic.is_empty() || !self.displays.is_empty(),
            !self.demands.is_empty() || self.result_requirements.is_some() || self.higher.is_some() || self.constructor_demands.is_some(),
        ]
    }
}
""")
    with (script / 'rows/graph/representations.rs').open('a') as out:
        out.write("""
impl Bindings {
    pub(in super::super) fn inventory_links(&self) -> bool {
        !self.cache.calls.is_empty() || self.cache.requests.is_some() || self.shared.is_some()
    }
}
""")
    with (script / 'text/interfaces.rs').open('a') as out:
        out.write("""
#[test]
fn audit_interface_traffic_2026() {
    let lib = Prelude::load_standard().unwrap();
    for group in GROUPS {
        let exports = prepare(&lib,group).unwrap();
        for (path, e) in exports {
            let mut stats = [0usize;7];
            let mut count=0;
            for scheme in e.functions.values().chain(e.methods.values().flatten()) {
                count+=1;
                for (n,bit) in stats.iter_mut().zip(scheme.inventory_fields()) {
                    *n+=usize::from(bit);
                }
            }
            eprintln!("INTERFACE {path} {} {} {count} {} {stats:?}",e.functions.len(),e.methods.len(),e.columns.len());
        }
    }
}
""")


def fixtures(root):
    from compare import inputs
    root.mkdir(exist_ok=True)
    inputs(root)
    for depth in [3, 12]:
        source = "".join(
            f"struct box{i} {{part:box{i+1}}}\n" for i in range(depth)
        ) + f"struct box{depth} {{amount:int}}\n"
        value = f"box{depth} {{amount:7}}"
        for i in reversed(range(depth)):
            value = f"box{i} {{part:{value}}}"
        source += "my f (x:box0) = x" + ".part" * depth + ".amount\n"
        (root / f"chain{depth}.yu").write_text(source + f"say: f ({value})\n")
    names = ["chain3", "chain12", "missing", "stats", "pcatools"]
    print(":".join(str(root.resolve() / f"{key}.yu") for key in names))


def summary(log):
    totals = {}
    slots = []
    current = None
    for line in log.read_text().splitlines():
        if "audit_interface_traffic_2026" in line:
            current = None
        if line.startswith("CASE "):
            current = totals[Path(line).name] = [0] * 5
        if line.startswith("INTERFACE "):
            head, bits = line.split("[")
            slots.append(list(map(int, head.split()[2:])) + ast.literal_eval("[" + bits))
        if current is None:
            continue
        if line.startswith("PROBE "):
            ports, dots, ready = map(int, line.split()[1:])
            current[0] += 1
            current[1] += ports
            current[2] += int(dots > 0 and not ready)
        if line.startswith("FINAL "):
            current[3] += 1
            current[4] += int(line.split()[1])
    if len(totals) != 5 or len(slots) != 14:
        raise ValueError("incomplete measurement; check the test binary and log")
    print("case probes ports no_direct_field finals final_ports")
    for key, values in totals.items():
        print(key, *values)
    print("interfaces", len(slots), *map(sum, zip(*slots)))


if __name__ == "__main__":
    {"instrument": instrument, "fixtures": fixtures, "summary": summary}[sys.argv[1]](
        Path(sys.argv[2])
    )
