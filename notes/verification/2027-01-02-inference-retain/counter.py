"""Use the same allocation hook for release accounting and whole-corpus checks."""
from pathlib import Path
import shutil
import subprocess
import sys

p=Path(sys.argv[1])
root=Path("notes/verification")
subprocess.run([sys.executable,"-B",root/"2027-01-01-inference-reuse/allocation.py",p],check=True)
out=p/"counter"
out.mkdir(exist_ok=True)
shutil.copyfile(p/"alloc/compare.py",out/"compare.py")
s=(p/"alloc/probe.rs").read_text()
body=r"""
thread_local! {
    static EVENTS: std::cell::RefCell<([(&'static str,u64);64],usize)> =
        const { std::cell::RefCell::new(([("",0);64],0)) };
}
fn emit(key:&'static str,amount:u64){
    EVENTS.with_borrow_mut(|(items,n)| {
        items[*n]=(key,amount);
        *n+=1;
    });
}

fn live()->u64 { LIVE.load(Relaxed) }

fn main() {
    let reverse=env::args().nth(1).unwrap()=="reverse";
    let file=PathBuf::from("examples/stats/stationarity.yu");
    let lib = Prelude::standard().unwrap();
    println!("part,name,amount");
    let start=live();
    let src:Arc<str> = fs::read_to_string(&file).unwrap().into();
    drop(lib.check_at(src,Some(&file),false).unwrap());
    let retained=live();
    yu_core::effect::nominal::syntax::script::release_history(reverse,live,emit);
    let end=live();
    println!("live,retained,{}",retained-start);
    println!("live,removed,{}",retained-end);
    println!("live,after,{}",end-start);
    EVENTS.with_borrow(|(items,n)| {
        let mut section="layout";
        for &(name,amount) in &items[..*n] {
            if name=="book" {section="freed";}
            println!("{section},{name},{amount}");
        }
    });
}
"""
(out/"probe.rs").write_text(s[:s.index("fn main()")]+body)
