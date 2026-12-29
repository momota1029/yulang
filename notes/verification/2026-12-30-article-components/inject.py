"""For the probe log only. Parse one typesetter from a separate source file."""
from pathlib import Path
import sys

root=Path(sys.argv[1])/"crates/yu-core/src/effect/nominal/syntax"
p=root/"prelude.rs"
s=p.read_text()
insert="""            fn typesetter(self) -> Option<&'static str> {
                let filename = match self { $(Self::$name => $path),* };
                if filename != "yumark/typeset.yu" { return None; }
                static SOURCE: OnceLock<Option<String>> = OnceLock::new();
                SOURCE.get_or_init(|| std::env::var_os("PROBE_TYPESET").map(|p| std::fs::read_to_string(p).unwrap())).as_deref()
            }

"""
sig="            fn source(self) -> &'static str {\n"
assert s.count(sig)==1
s=s.replace(sig,insert+sig+"                if let Some(src) = self.typesetter() {return src;}\n")
s=s.replace('if lib.standard_entry && lib.testing.is_some() {','if lib.standard_entry && lib.testing.is_some() && self.typesetter().is_none() {')
p.write_text(s)
p=root/"script/rows/source/handler.rs"
s=p.read_text()
assert s.count("keys.len()<8")==1
s=s.replace("keys.len()<8","keys.len()<1024")
point="        let mut keys = Vec::new();"
assert s.count(point)==1
s=s.replace(point,point+"""
        if dots.len()>1 || !g.pending_calls.is_empty() {
            for call in &g.pending_calls {
                keys.push(format!("call{:?}", call.site.text_range()));
            }
        }""")
s=s.replace("keys.push(name.to_string());", """keys.push(format!("{}{}",
            if dot.capture_type(d,g,schedule).is_some() { "+" }
            else if g.declared_owner(dot.value).is_some() { "=" } else { "" }, name));""")
p.write_text(s)
