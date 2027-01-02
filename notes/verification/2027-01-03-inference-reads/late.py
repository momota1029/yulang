"""Run the probe only after existing fast paths have declined the call."""

import sys
from pathlib import Path

root = Path(sys.argv[1]).resolve(strict=True)
assert not any((p / ".git").exists() for p in (root, *root.parents))
s = root / "crates/yu-core/src/effect/nominal/syntax/script"
a = s / "apply.rs"
text = a.read_text()
start = text.index("        let result=relocate::audit::pilot::around")
end = text.index("        probe::end(self,&result);", start)
text = (
    text[:start]
    + """        relocate::audit::pilot::visit();
        let result=if self.calls.is_some() {
            self.check_call(f,local,bound_at,site)
        } else {
            self.expand_call(f,local,bound_at,site)
        };
"""
    + text[end:]
)
anchor = "    fn expand_call(\n        &mut self,\n        f: &Definition,"
assert text.count(anchor) == 1
text = text.replace(anchor, anchor.replace("&Definition", "&Rc<Definition>"))
start = text.index("self.function_numbers(f, &mut local);", start)
end = text.index("\n    }\n\n    fn check_return(", start)
# The ordinary path still completes any previously initiated recording.
text = (
    text[:start]
    + """        if pending.is_some(){
            return self.finish_expansion(f,local,bound_at,site,pending)
        }
        relocate::audit::pilot::around(self,f,local,bound_at,site,|d,local,bound|{
            d.finish_expansion(f,local,bound,site,None)
        })
    }
    fn finish_expansion(&mut self,f:&Definition,mut local:Env,bound_at:BoundAt,site:&Node,
        pending:Option<scalar_calls::Start>)->Check<Data>{
        """
    + text[start:]
)
a.write_text(text)

p = s / "relocate/audit/pilot.rs"
text = p.read_text()
begin = text.index("    let id = CACHE.with_borrow_mut")
end = text.index("    if id == 0", begin)
old = text[begin:end]
assert "c.next += 1;" in old
text = (
    text[:begin]
    + old.replace("with_borrow_mut", "with_borrow").replace(
        "        c.next += 1;\n", ""
    )
    + text[end:]
)
text += """
pub(in crate::effect::nominal::syntax::script) fn visit() {
    if MODE.with(|m|matches!(m,Mode::Count|Mode::Compare)){
        CACHE.with_borrow_mut(|c|c.next+=1);
    }
}
"""
# Timing mode omits ID bookkeeping. It must still enter the same calls.
text = text.replace(
    "if c.hidden > 0 { 0 } else { c.next }",
    "if c.hidden > 0 { 0 } else { c.next.max(1) }",
)
assert "c.next.max(1)" in text
p.write_text(text)
