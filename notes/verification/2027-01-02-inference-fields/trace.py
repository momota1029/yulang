"""Add receiver observations to the private archive after inference-retries/trace.py."""
from pathlib import Path
import sys

root = Path(sys.argv[1]).resolve(strict=True)
if any((p / ".git").exists() for p in (root, *root.parents)):
    raise ValueError("expected a private archive")
rows = root / "crates/yu-core/src/effect/nominal/syntax/script/rows"


def change(path, old, replacement):
    p = rows / (path + ".rs")
    s = p.read_text()
    assert s.count(old) == 1, (path, old, s.count(old))
    p.write_text(s.replace(old, replacement))


handler = "source/handler"
change(handler, '        let mut solved = g.decision_probe();', '''
        if !reads.is_empty() && positions.is_empty() && dots.is_empty() && g.pending_infix.is_empty() {
            g.read_trace(&reads);
        }
        let mut solved = g.decision_probe();''')
change(handler, '            if !fields::resolve(d, g, &mut facts, &mut reads)? {', '''
            for &(s,t) in &reads {
                eprintln!("LOOK {s} {t} {} {} {}", solved.declared_owner(s).is_some() as u8,
                    solved.has_product(s) as u8, solved.is_top(s) as u8);
            }
            if !fields::resolve(d, g, &mut facts, &mut reads)? {''')
change(handler, '            projected |= reads.len() < count;', '''
            eprintln!("LATER {}", reads.len());
            projected |= reads.len() < count;''')
change(handler, '            for (source, row) in reads.drain(..) {', '''
            eprintln!("DEMAND {}", reads.len());
            for (source, row) in reads.drain(..) {''')
change(handler + "/supplied", '        if self.tried || reads.is_empty() || !d.casts.is_empty() {', '''
        eprintln!("TRY {} {} {}", self.tried as u8, d.casts.is_empty() as u8, reads.len());
        if self.tried || reads.is_empty() || !d.casts.is_empty() {''')
change(handler + "/supplied", '        let stalled = reads.iter().all(|&(s, _)| support.open(s));', '''
        eprintln!("SUPPORT {} {}", reads.iter().filter(|&&(s,_)| support.open(s)).count(),
            reads.iter().filter(|&&(s,_)| support.record(g,s)).count());
        let stalled = reads.iter().all(|&(s, _)| support.open(s));''')
supplied = rows / "source/handler/supplied.rs"
text = supplied.read_text()
idx = text.index('    pub(super) fn reads(')
proposal = text.index('        self.tried = true;', idx)
success = text.index('        Some(())', text.index('tests::READS.update', proposal))
text = (text[:proposal] + '        eprintln!("PROPOSE");\n' + text[proposal:success]
        + '        eprintln!("TAKEN");\n' + text[success:])
if "fn commit(" in text:
    text = text.replace('        let consume = trial.can_consume(d, schedule);',
                        '        let consume = trial.can_consume(d, schedule);\n'
                        '        if consume { eprintln!("OWNED_READ"); }')
supplied.write_text(text)
change("graph/casts", '            self.record_read_result(source, row, source);\n            self.flow(source, row);', '''
            eprintln!("RECORD {source} {row}");
            self.record_read_result(source, row, source);
            self.flow(source, row);''')
change("graph/casts", '        self.record_read_result(source, row, checked);', '''
        eprintln!("CONVERSION {source} {row} {checked}");
        self.record_read_result(source, row, checked);''')
with (rows / "graph.rs").open("a") as f:
    f.write("""
impl Graph {
    pub(super) fn read_trace(&self, reads: &[(Id, Id)]) {
        let reasons = [
            ("calls", !self.pending_calls.is_empty()), ("writes", !self.indexed_writes.is_empty()),
            ("defaults", !self.defaults.is_empty()), ("casts", self.casts.is_some()),
            ("families", self.families.is_some()), ("shared", !self.shared.values.is_empty()),
            ("quantified", !self.quantified.is_empty()), ("rigid", !self.rigid.is_empty()),
            ("options", self.may_meet_option_inputs()),
            ("reference", self.variants.values().any(|(h,_)| h.owner == Nominal::Reference)),
        ];
        let blocked = reasons.iter().filter_map(|&(name,b)| b.then_some(name)).collect::<Vec<_>>();
        eprintln!("READSET {} {} {} {} {} {} {} /{}", self.census.0, self.ports.len(),
            self.pending.len(), self.products.len(), self.elements.len(), self.has_top as u8,
            self.operators.len(), blocked.join("+"));
        for &(s,t) in reads {
            eprintln!("INPUT {s} {t} {} {} {} {}", self.declared_owner(s).is_some() as u8,
                self.has_product(s) as u8, self.is_top(s) as u8, self.field_reads[&t].len());
        }
    }
}
""")
