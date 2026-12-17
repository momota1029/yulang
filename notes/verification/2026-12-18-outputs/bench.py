"""Compare the actual two propagation loops after encoding each seed.

Run in a full checkout, at the root, with a host rustc. No Cargo profile
or target files change. This includes table allocation and destruction.
"""

from pathlib import Path
from subprocess import check_output, run
from tempfile import TemporaryDirectory

folder = Path("crates/yu-core/src/effect/nominal/syntax/script/rows/graph")
# Identify file contents so that recording a change on top of another
# contributor's commits does not invalidate the baseline.
original = {
    "representations.rs": "575329a90a8b0ac4310180a63a0fb1507fa27e33",
    "representations/transport.rs": "ce6597012078e7579b593006858f5b7cfbfa7fcc",
}


def baseline(path):
    return check_output(["git", "cat-file", "blob", original[path]], text=True)


def part(text, start, end):
    i = text.index(start)
    return text[i : text.index(end, i + 1)]


table = baseline("representations.rs")
types = baseline("representations/transport.rs")
packed = (folder / "representations/packed.rs").read_text()
src = (
    """
#![allow(dead_code)]
use std::hint::black_box;
use std::time::Instant;
type Id=usize;
enum Base { Rat,Float }
mod four{
    use super::*;
    use transport::Flags;
    mod transport{
"""
    + part(types, "#[derive(Clone, Copy, Debug", "impl Bits {")
    + "}\n"
    + part(table, "#[derive(Debug)]\nstruct Marks", "fn transpose")
    + """
    impl Table {
"""
    + part(table, "    fn propagate(", "    fn get(&self")
    + "}\n"
    + part(table, "fn mark(after:", "impl Graph {")
    + """
    fn seeds(input:&[u8])->Vec<Flags>{
        use transport::Bits;
        input.iter().map(|v| Flags{
            wide:Bits{hit:v&1!=0,excluded:v&2!=0},
            rational:Bits{hit:v&4!=0,excluded:v&8!=0},
        }).collect()
    }
    pub fn solve(g:&[Vec<Id>],input:&[u8])->Vec<u8>{
        let s=seeds(input);
        let t=Table::propagate(g, |i|s[i]);
        (0..g.len()).map(|i|t.wide.hit[i] as u8 |
            (t.wide.excluded[i] as u8)<<1 | (t.rational.hit[i] as u8)<<2 |
            (t.rational.excluded[i] as u8)<<3).collect()
    }
    pub fn time(g:&[Vec<Id>],input:&[u8],n:usize)->u128{
        let s=seeds(input);
        let now=Instant::now();
        for _ in 0..n {
            let t=black_box(&s);
            black_box(Table::propagate(black_box(g), |i|t[i]));
        }
        now.elapsed().as_nanos()/n as u128
    }
}
mod one {
    use super::*;
    use packed::Flags;
    struct Table(Vec<Flags>);
    mod packed{
"""
    + packed
    + """
    }
    fn seeds(input:&[u8])->Vec<Flags>{
        input.iter().map(|v|Flags::pack(v&1!=0,v&2!=0,v&4!=0,v&8!=0)).collect()
    }
    pub fn solve(g:&[Vec<Id>],input:&[u8])->Vec<u8>{
        let s=seeds(input);
        Table::propagate(g, |i|s[i]).0.iter().map(|v|v.0).collect()
    }
    pub fn time(g:&[Vec<Id>],input:&[u8],n:usize)->u128{
        let s=seeds(input);
        let now=Instant::now();
        for _ in 0..n {
            let t=black_box(&s);
            black_box(Table::propagate(black_box(g), |i|t[i]));
        }
        now.elapsed().as_nanos()/n as u128
    }
}
fn main(){
    println!("shape\\tV\\tE\\treps\\tfour_ns\\tpacked_ns\\tfour_over_packed");
    for v in [16usize,128,1024,8192,65536] {
        for mode in ["cold","single","joint","split","fork","cycle"]{
            let mut input=vec![0u8;v];
            let mut g=vec![Vec::new();v];
            for i in 0..v-1{g[i].push(i+1);}
            match mode{
                "cold"=>{},
                "single"=>input[0]=1,
                "joint"=>input[0]=15,
                "split"=>for k in 0..4 {input[k]=1<<k;},
                "fork"|"cycle"=>{
                    for i in 0..v{
                        if i%7==0{input[i]=((i*13)%15+1) as u8;}
                        for offset in [5,11] {
                            if i+offset<v {g[i].push(i+offset);}
                        }
                    }
                    if mode=="cycle" {g[v-1].push(0);}
                }
                _=>unreachable!(),
            }
            assert_eq!(four::solve(&g,&input),one::solve(&g,&input));
            let n=(90000/v).max(2);
            let mut times=[Vec::new(),Vec::new()];
            for k in 0..=11 {
                for i in [k%2,1-k%2]{
                    let elapsed=[four::time,one::time][i](&g,&input,n);
                    if k!=0{times[i].push(elapsed);}
                }
            }
            for t in &mut times {t.sort_unstable();}
            let [a,b]=times.map(|t|t[5]);
            let e:usize=g.iter().map(Vec::len).sum();
            println!("{mode}\\t{v}\\t{e}\\t{n}\\t{a}\\t{b}\\t{:.2}",a as f64/b as f64);
        }
    }
}
"""
)
with TemporaryDirectory() as d:
    path = Path(d) / "dispatch.rs"
    path.write_text(src)
    exe = path.with_suffix("")
    run(["rustc", "--edition=2024", "-O", path, "-o", exe], check=True)
    run([exe], check=True)
