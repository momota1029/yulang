"""After instrument.py, separate for callbacks and finishing their catches."""
from pathlib import Path
import sys

base = Path(sys.argv[1])/"crates/yu-core/src/effect/nominal/syntax"
module = base/"script"
name = "crate::effect::nominal::syntax::script::BodyWork"

def patch(path, parts):
    s = path.read_text()
    for old,new in parts:
        assert s.count(old)==1, old
        s = s.replace(old,new)
    path.write_text(s)

patch(module/"apply.rs",[
    ("        self.activate_numbers(&body, &mut local);\n        // A lambda",f"""
        let mut timer = (lambda.kind()==K::ForStatement)
            .then(|| {name}::begin(&lambda, 0, self.steps.len()));
        self.activate_numbers(&body, &mut local);
        // A lambda"""),
    ("        Ok(release(value))\n    }\n\n    fn supply_action", """        if let Some(t) = &mut timer {t.emitted(self.steps.len());}
        Ok(release(value))
    }

    fn supply_action"""),
])
patch(module/"effects/emit.rs",[
    ("        let result = self.emit_arms(region, local, spec, site, value);",f"""
        let mut timer = (site.kind()==K::CatchExpression)
            .then(|| {name}::begin(site, 0, self.steps.len()));
        let result = self.emit_arms(region, local, spec, site, value);
        if let Some(t) = &mut timer {{t.emitted(self.steps.len());}}"""),
    ("        self.note_late_operations(owner, &spec, start);",f"""
        let early = self.effects.sends.len();
        self.note_late_operations(owner, &spec, start);
        if site.kind()==K::CatchExpression {{
            let needed = self.effects.sends[start..].iter().any(|q| {{
                spec.operations.iter().any(|(id,_,_)| *id==q.operation)
                     && !q.hidden.contains(&owner)
            }});
            {name}::caught(matches!(raw,Port::Unit), early!=self.effects.sends.len(),
                            self.effects.sends.len()==start, needed);
        }}""")
])
patch(base/"script.rs",[
    ("struct OpenWork {","struct OpenWork {\n    flags: u8,"),
    ("OpenWork { node:","OpenWork { flags: 0, node:"),
    ("impl BodyWork {", """impl BodyWork {
    fn caught(unit: bool, late: bool, empty: bool, needed: bool) {
        BODY_WORK.with_borrow_mut(|d| {
            let n = *d.stack.last().unwrap();
            d.rows[n].flags = 16 + unit as u8 + 2*(late as u8) + 4*(empty as u8) + 8*(needed as u8);
        });
    }"""),
    ("                let r = w.node.text_range();", """                let r = w.node.text_range();
                if w.flags>0 {
                    writeln!(&mut out, "catch_work {} {} {}",u32::from(r.start()),u32::from(r.end()),w.flags).unwrap();
                }""")
])
