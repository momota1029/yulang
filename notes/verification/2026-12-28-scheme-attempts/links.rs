//! Compare the complete observation with and without the receiver shortcut.
use yu_core::effect::nominal::syntax::Prelude;
fn main() {
    let lib = Prelude::standard().unwrap();
    let mut n = 0;
    for ty in ["int", "bool", "string"] {
        for value in ["9", "false", "\"ok\""] {
            for field in ["x1", "other", "missing"] {
                for link in [
                    "p.a",
                    "(if flag: p.a else: p.b)",
                    "(if flag: p.a else: p)",
                    "id p.a",
                    "(p.a)",
                ] {
                    for op in [
                        "A",
                        "A + 1",
                        "if A: 1 else: 2",
                        "A + false",
                        "(A,p.b.x1)",
                        "(p.a.x1,A)",
                        "A.show",
                        "(A,p.bad)",
                    ] {
                        for formal in ["p:row", "p"] {
                            let use_site = op.replace("A", &format!("({link}).{field}"));
                            let text = format!(
                                "struct item {{x1:{ty},other:int}}\nstruct row {{a:item,b:item}}\nour id v=v\nour f (flag:bool) ({formal}) = {use_site}\nmy a = item {{x1:{value},other:7}}\nsay: f true (row {{a:a,b:a}})"
                            );
                            match lib.inspect_script(text.into()) {
                                Ok((script, types)) => {
                                    let mut out = Vec::new();
                                    let result = script.run(&mut out, 256);
                                    println!(
                                        "{n} ok {types:?} {} {result:?} {out:?}",
                                        script.control_words()
                                    );
                                }
                                Err(e) => println!("{n} err {e:?}"),
                            }
                            n += 1;
                        }
                    }
                }
            }
        }
    }
}
