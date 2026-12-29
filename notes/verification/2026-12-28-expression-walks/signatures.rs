//! Compare local annotation diagnostics and exported types across revisions.
use yu_core::effect::nominal::syntax::Prelude;

fn main() {
    let lib = Prelude::standard().unwrap();
    let mut accepted = 0;
    let mut rejected = 0;
    for owner in ["our p()=", r"our p=\()->"] {
        for prefix in ["", "my plain=42;", "my a:int=1;my q(x:int)=x;"] {
            for binding in [
                "my g(x:T)=x",
                "my g():T=1",
                "my g(x:list T)=x",
                r"my g=\(x:T) -> x",
                "my v:T=1",
                "my (v:T,w)=(1,2)",
                r"my g:T -> int=\x -> 1",
                "my g()={my y:T=1;y}",
            ] {
                for ty in ["int", "unknown_local"] {
                    for tail in ["2", "my z:unknown_later=2;z"] {
                        let binding = binding.replace('T', ty);
                        let src = format!("{owner}{{{prefix}{binding};{tail}}}\nsay 3");
                        match lib.inspect_script(src.into()) {
                            Ok((_, types)) => {
                                println!("ok {types:?}");
                                accepted += 1;
                            }
                            Err(issue) => {
                                println!("{:?} {:?}", issue.cause, issue.range);
                                rejected += 1;
                            }
                        }
                    }
                }
            }
        }
    }
    println!("{accepted} accepted, {rejected} rejected");
}
