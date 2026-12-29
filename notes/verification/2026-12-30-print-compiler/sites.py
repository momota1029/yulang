"""For temporary copies only. Count visits to each immutable node."""
from pathlib import Path
import sys
s = Path(sys.argv[1])/"crates/yu-core/src/effect/nominal/syntax/script"
body = s.with_suffix(".rs")
src = body.read_text().replace("        Ok(Some(script))\n", """        visits::show();
        Ok(Some(script))
""")
body.write_text(src + r"""
mod visits {
    use super::*;
    use std::cell::RefCell;
    use std::time::Instant;
    type T = rustc_hash::FxHashMap<(&'static str,Node),[u64;4]>;
    thread_local!{static COUNTS: RefCell<T> = RefCell::default();}
    pub(super) fn add(tag:&'static str,n:&Node,ns:u64,cells:usize,done:bool){
        COUNTS.with_borrow_mut(|c|{
            let v=c.entry((tag,n.clone())).or_default();
            v[0]+=1;v[1]+=ns;v[2]+=cells as u64;v[3]+=u64::from(done);
        });
    }
    pub(super) struct Time<'n>(&'static str,&'n Node,Instant);
    impl Drop for Time<'_>{
        fn drop(&mut self){
            add(self.0,self.1,self.2.elapsed().as_nanos() as u64,0,true);
        }
    }
    pub(super) fn begin<'n>(tag:&'static str,n:&'n Node)->Time<'n>{
        Time(tag,n,Instant::now())
    }
    pub(super) fn show(){
        let counts=COUNTS.take();
        for ((tag,n),[total,ns,cells,done]) in counts {
            let sample=n.parent().unwrap_or_else(||n.clone()).text().to_string().chars().take(76)
                .collect::<String>().split_whitespace().collect::<Vec<_>>().join(" ");
            eprintln!("visit\t{tag}\t{total}\t{ns}\t{cells}\t{done}\t{:?}\t{sample}",n.text_range());
        }
    }
}
""")


def change(name, pairs):
    target = s/(name+".rs")
    data = target.read_text()
    for a,b in pairs:
        assert data.count(a) == 1, (name,a,data.count(a))
        data = data.replace(a, b)
    target.write_text(data)


change("rows", [("        let ids: HashMap<_, _> = group\n            .iter()\n            .enumerate()",
    """        let _solve = visits::begin("solve",&group[0].body);
        let ids: HashMap<_, _> = group
            .iter()
            .enumerate()"""),
    ("if let Some(schemes) = source::component(self, &members, schedule, &mut buffers) {",
    """let start = std::time::Instant::now();
                let evaluated = source::component(self, &members, schedule, &mut buffers);
                visits::add("component",&members[0].body,start.elapsed().as_nanos() as u64,members.len(),evaluated.is_some());
                if let Some(schemes) = evaluated {""")])
change("effects/tail", [("        let bound_at = bound.pc;", """        let begin=std::time::Instant::now();
        let prior=self.steps.len();
        let bound_at = bound.pc;"""),
    ("""        result
    }

    pub(in super::super) fn dictionary_body""", """        visits::add("function",&f.body,begin.elapsed().as_nanos() as u64,self.steps.len().saturating_sub(prior),true);
        result
    }

    pub(in super::super) fn dictionary_body""")])
change("expression", [("self.0.borrow().get(n).cloned()", """{
        let found=self.0.borrow().get(n).cloned();
        visits::add("lookup",n,0,0,found.is_some());
        found
    }"""),
    ("fn emit_expression(&mut self, env: &mut Env, n: &Node) -> Check<Data> {", """fn emit_expression(&mut self, env: &mut Env, n: &Node) -> Check<Data> {
        visits::add("expression",n,0,0,true);""")])
