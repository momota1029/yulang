"""Describe forwarding between adjacent scalar selections in an isolated tree."""
from pathlib import Path
import sys

vm = Path(sys.argv[1]) / "crates/yu-core/src/recursive/branch/vm"
rs = vm.with_suffix(".rs")


def patch(p, before, after):
    s = p.read_text()
    assert s.count(before) == 1, before
    p.write_text(s.replace(before, after))


patch(rs, "        let list = |i| kind(i) == handlers::Kind::List;", """
        READS.with_borrow_mut(|r| *r = vec![0; initializers]);
        let mark = |i| READS.with_borrow_mut(|r| if let Some(x) = r.get_mut(i) { *x = 2; });
        let ordinary = &mask;
        let mask = |i| { mark(i); ordinary(i) };
        let list = |i| kind(i) == handlers::Kind::List;""")
patch(rs, "Step::Eval(i) => kind(i) == handlers::Kind::Scalar && mask(i).is_some(),",
          "Step::Eval(i) => kind(i) == handlers::Kind::Scalar && ordinary(i).is_some(),")
patch(rs, "                    pc += run.execute", """
                    run.edge(steps, pc-1, &machine.stack, &choices)?;
                    pc += run.execute""")
with rs.open("a") as f:
    f.write("""
thread_local! { static READS: std::cell::RefCell<Vec<u8>> = Default::default(); }
""")
select = vm/"select.rs"
patch(select, "        let mut fields = Vec::new();", """
        super::READS.with_borrow_mut(|r| {
            for body in image.bodies.iter() {
                for op in &body.code {
                    match op {
                        I::Capture(i) => if let Some(x) = r.get_mut(*i) { *x = x.saturating_add(1); },
                        I::CapturedIndex(s) => r[s.start..s.start+s.count].fill(2),
                        _ => (),
                    }
                }
            }
        });
        let mut fields = Vec::new();""")
with select.open("a") as f:
    f.write(r"""
impl Selection {
    pub(super) fn edge(&self, steps: &[Step], pc: usize, cells: &[Slot], choices: &Choices) -> Option<()> {
        if self.lists { return Some(()); }
        let n = self.fields.len();
        let end = self.first+n;
        let b = arm(self.test,cells)?;
        let mut j = pc+n;
        let mut label = "end";
        for _ in 0..12 {
            match steps.get(j) {
                Some(Step::Jump(next)) if *next>j => {j=*next;continue;}
                Some(Step::Select(next)) if next.lists => { label="list"; j+=next.fields.len();continue; }
                Some(Step::Select(next)) => {
                    let nb = arm(next.test,cells).unwrap_or(2);
                    let mut points = [0;2];
                    for (k,f) in next.fields.iter().enumerate() {
                        for side in 0..2 {
                            if f[side] == Source::Cell((self.first+k) as u32) {points[side]+=1;}
                        }
                    }
                    let straight = points.contains(&n) && n==next.fields.len();
                    let feeds = nb<2 && points[nb]==n && n==next.fields.len();
                    let check = next.test.is_none_or(|i| (i as usize)<self.first);
                    label = if !straight {"other"} else if !check {"test"} else if !feeds {"off"} else {"feeds"};
                    break;
                }
                Some(Step::Assign(_)) => label="assign",
                Some(Step::Unless{..}) => label="guard",
                Some(Step::Set{..}) => label="set",
                Some(Step::Handler(_)) => label="handler",
                Some(Step::Eval(_)) => label="eval",
                Some(_) => label="misc",
                None => (),
            }
            break;
        }
        let uses = super::READS.with_borrow(|r| r[self.first..end].iter().filter(|&&k| k<=1).count());
        let pending = choices.has_pending();
        let start = self.fields[0][b];
        let chain = matches!(start,Source::Cell(x) if (x as usize)+n <= self.first &&
            self.fields.iter().enumerate().all(|(i,pair)|pair[b]==Source::Cell(x+i as u32)));
        eprintln!("edge {pc} {} {n} {uses} {label} {} {pending} {chain} {b}", self.first, j-pc-n);
        Some(())
    }
}
""")
