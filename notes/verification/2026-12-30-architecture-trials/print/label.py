"""Log candidate matches only. Always call the original solver."""
from pathlib import Path
import sys
s=Path(sys.argv[1])/"crates/yu-core/src/effect/nominal/syntax/script"
f=s.with_suffix(".rs")
code=f.read_text()
for text,label in [("let (mut headers, has_initializers) = d.linked_headers(","header"),
                   ("d.infer_linked_rows(&ready,", "ready"),
                   ("d.infer_linked_rows(&deferred,","deferred")]:
    assert code.count(text)==1
    code=code.replace(text,'eprintln!("phase\\t'+label+'");\n'+text)
f.write_text(code)
f=s/"rows.rs"
code=f.read_text()
code+=r'''
thread_local!{
    static START:std::cell::Cell<bool>=const{std::cell::Cell::new(false)};
    static FILES:std::cell::RefCell<std::collections::HashMap<Node,usize>>=Default::default();
}
fn signature(f:&Definition)->String{
    let n=&f.body;
    let root=n.ancestors().last().unwrap();
    let index=FILES.with_borrow_mut(|m|{
        let next=m.len();
        *m.entry(root.clone()).or_insert_with(||{
            eprintln!("file\t{next}\t{:?}",root.text().to_string());
            next
        })
    });
    format!("{index}:{:?}",n.text_range())
}
'''
needle="self.solve_with(group, &mut Schedule::default(), None, linked_waits)"
assert code.count(needle)==1
code=code.replace(needle,'START.set(true);\n'+needle)
i=code.index("fn solve_with(")
j=code.index("if group.is_empty()",i)
code=code[:j]+'''let tracking=START.replace(false);
        if tracking {eprintln!("group\\t{}",group.len());}
        '''+code[j:]
needle="if let Some(schemes) = source::component(self, &members, schedule, &mut buffers) {"
assert code.count(needle)==1
code=code.replace(needle,r'''let prior=self.plan_count();
                let result=source::component(self, &members, schedule, &mut buffers);
                if tracking {
                    let key=component.iter().map(|&i|{
                        let edges=schedule.edges[i].iter().map(|&to|signature(&group[to])).collect::<Vec<_>>().join(",");
                        format!("{}>{}",signature(&group[i]),edges)
                    }).collect::<Vec<_>>().join(";");
                    let state=match &result {
                        Some(Ok(v)) if v.iter().all(|s|s.captures.is_none() && s.stored.is_none() && s.weak_names.is_empty() && !s.live_variables)
                            && self.plan_count()==prior && !schedule.changed && schedule.missing.is_none() && schedule.invalid.is_none()=>"candidate",
                        Some(Ok(_))=>"other",
                        _=>"open"
                    };
                    eprintln!("part\t{state}\t{key}");
                }
                if let Some(schemes)=result {''')
f.write_text(code)
