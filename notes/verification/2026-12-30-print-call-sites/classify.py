"""After sites.py, count the path to each closed-scalar decision."""
from pathlib import Path
import sys

path=Path(sys.argv[1])/"crates/yu-core/src/effect/nominal/syntax/script/scalar_calls.rs"
s=path.read_text()
a=s.index("        let ordinary = Action::Compile(None);")
b=s.index("        let input = self.cells.len();",a)
text=s[a:b]
parts=text.split("return ordinary")
# Emit an expression of type never in each returning branch.
names="outside layout result parameters rejected numeric inputs fixedfirst defer missing".split()
assert len(parts)==len(names)+1,(len(parts),len(names))
def tag(label):
    return 'visits::add("sc-'+label+'",&f.body,0,0,true);'
text=parts[0]+''.join('{'+tag(label)+'return ordinary }'+rest for label,rest in zip(names,parts[1:]))
text=text.replace('return Action::Reuse',tag("reuse")+'return Action::Reuse')
text=text.replace('                Inputs::new(local, layout)\n','                '+tag("depth")+'Inputs::new(local, layout)\n')
s=s[:a]+text+s[b:]
s=s.replace('let body = self.closed(d, &result);','''let length=d.steps.len()-self.pc;
        let body = self.closed(d, &result);
        let label=match body.as_ref().map(|b| &b.code) {
            Some(Code::Shared(..))=>"sc-shared",
            Some(Code::Inline(..))=>"sc-inline",
            Some(Code::Record(..))=>"sc-record",
            None=>"sc-first-failure",
        };
        visits::add(label,&f.body,0,length,true);''')
path.write_text(s)
