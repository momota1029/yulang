"""Attribute each anonymous read/write to the code that emitted it."""

import sys
from pathlib import Path

root = Path(sys.argv[1]).resolve(strict=True)
assert not any((p / ".git").exists() for p in (root, *root.parents))
s = root / "crates/yu-core/src/effect/nominal/syntax/script"


def sub(file, before, after):
    p = s / file
    src = p.read_text()
    assert src.count(before) == 1, before
    p.write_text(src.replace(before, after))


sub(
    "scalar_calls.rs",
    "relocate::shared(self.input);",
    """relocate::shared((self.input,d.steps.len(),
            d.steps.len()+sources.len()+control.len(),d.cells.len()));""",
)
r = "relocate.rs"
# Shared copy_out emits an Expr::Read plus its own Eval. Only the
# initializer reads a scratch address. Use half-open step intervals.
sub(r, "executed:Vec<usize>,", "executed:Vec<(usize,usize,usize,usize)>,")
sub(r, "shared(input:usize)", "shared(input:(usize,usize,usize,usize))")
sub(
    r,
    "    atoms: Vec<Atom>,",
    "    atoms: Vec<Atom>,\n    origins: HashMap<usize,usize>,",
)
sub(
    r,
    "        let mut atoms = Vec::new();",
    """        let mut origins = HashMap::new();
        let mut atoms = Vec::new();""",
)
sub(r, "            atoms,", "            atoms,\n            origins,")
sub(
    r,
    "b.scratch_pool.retain(|x| h.executed[b.shared_start..].contains(&x.input));",
    """let emissions=&h.executed[b.shared_start..];
        b.scratch_pool.retain(|x| emissions.iter().any(|e|e.0==x.input));""",
)
sub(r, ".region(d, &b, value)", ".region(d, &b, value, emissions, &mut origins)")
sub(
    "relocate/audit/pilot.rs",
    ".region(d, b, v)",
    ".region(d, b, v, &[], &mut HashMap::new())",
)
e = "relocate/encode.rs"
sub(
    e,
    "b: &Mark, value: &Data) -> CheckTape {",
    """b: &Mark, value: &Data, emissions:&[(usize,usize,usize,usize)],
        origins:&mut HashMap<usize,usize>) -> CheckTape {
        let mut claim=|start:usize, out:&[Atom], input:usize, initial:bool|{
            for k in start..out.len() {
                if matches!(out[k],Atom::Write(_)) || (!initial && matches!(out[k],Atom::Read(_))){
                    if origins.insert(k,input).is_some(){return Err("ambiguous-pc")}
                }
            }
            Ok(())
        };""",
)
sub(
    e,
    """for (init, event) in cells.iter().zip(&d.publish[b.cell..]) {
            self.event(event)?;
            self.expr(init)?;""",
    """for (index,(init, event)) in cells.iter().zip(&d.publish[b.cell..]).enumerate() {
            self.event(event)?;
            let start=self.out.len();
            self.expr(init)?;
            for &(input,_,_,copy) in emissions{
                if copy==b.cell+index {claim(start,self.out,input,false)?}
            }""",
)
sub(
    e,
    """for step in &d.steps[b.pc..] {
            self.step(step, &d.steps)?;""",
    """for (index,step) in d.steps[b.pc..].iter().enumerate() {
            let start=self.out.len();
            self.step(step, &d.steps)?;
            for &(input,from,to,_) in emissions {
                if (from..to).contains(&(b.pc+index)){
                    claim(start,self.out,input,matches!(step,Step::Set{..}))?
                }
            }""",
)
t = "relocate/scratch.rs"
src = (s / t).read_text()
sub(
    t,
    src[src.index("pub(super) fn plan(") : src.index("pub(super) fn report(")],
    Path(__file__).with_suffix(".rs").read_text(),
)
sub(
    t,
    "    fixed: usize,",
    """    fixed: usize,
    split: HashSet<usize>,
    merge: HashSet<usize>,
    overlap: HashSet<usize>,
    disagree: HashSet<usize>,""",
)
sub(
    t,
    "    let owners = p",
    """    eprintln!("origin {} {} {} {} {} {}",new.id,p.overlap.len(),p.disagree.len(),p.split.len(),p.merge.len(),p.map.len());
    let owners = p""",
)
sub(t, "let moved = |i: usize|", "let moved = |k:usize,i: usize|")
sub(t, "return map.get(&i)", "return map.get(&k)")
sub(
    t,
    "for (x, y) in old.atoms.iter().zip(&new.atoms)",
    "for (k,(x,y)) in old.atoms.iter().zip(&new.atoms).enumerate()",
)
sub(t, "let target = moved(*i)?;", "let target = moved(k,*i)?;")
