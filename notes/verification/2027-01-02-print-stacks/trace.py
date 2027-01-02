"""Count expansion requests in a disposable tree, separately from sampling."""
from pathlib import Path
import sys

p = Path(sys.argv[1])/"crates/yu-core/src/effect/nominal/syntax/script/apply.rs"
s = p.read_text()
boundary = "        self.expand_call(f, local, bound_at, site)\n"
assert s.count(boundary) == 1 and s.count("self.expand_call(") == 1
s = s.replace(boundary, r'''        let file = self.link.and_then(|link| link.source_of(&f.body)).flatten();
        let path = file.as_ref().and_then(|source| source.to_str()).unwrap_or("?");
        let root = f.body.ancestors().last().unwrap();
        let decl = f.body.parent().and_then(|p| p.parent());
        eprintln!("start\\t{}\\t{}\\t{}\\t{}\\t{}\\t{}\\t{}",
                  path, usize::from(root.text_range().end()),
                  usize::from(decl.as_ref().unwrap_or(&f.body).text_range().start()),
                  usize::from(f.body.text_range().start()),
                  usize::from(f.body.text_range().end()),
                  usize::from(site.text_range().start()), self.steps.len());
        let result = self.expand_call(f, local, bound_at, site);
        eprintln!("end\\t{}", self.steps.len());
        result
''')
start = s.index("    fn expand_call(")
end = s.index("    fn check_return(", start)
block = s[start:end]
assert block.count("scalar_calls::Action::Reuse(result) => return Ok(result),") == 1
block = block.replace("scalar_calls::Action::Reuse(result) => return Ok(result),",
                      'scalar_calls::Action::Reuse(result) => {eprintln!("reuse"); return Ok(result)},')
block = block.replace("return self.abstract_body", 'eprintln!("abstract"); return self.abstract_body')
block = block.replace("self.function_numbers(f, &mut local);",
                      'eprintln!("body"); self.function_numbers(f, &mut local);')
p.write_text(s[:start] + block + s[end:])
