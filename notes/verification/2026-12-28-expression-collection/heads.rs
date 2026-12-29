//! Compare application-head resolution and diagnostic locations across revisions.
use yu_core::effect::nominal::syntax::Prelude;

fn main() {
    let lib = Prelude::standard().unwrap();
    let (mut accepted, mut rejected, mut origins, mut shapes) = (0, 0, 0, 0);
    let mut check = |src: String| match lib.inspect_script(src.into()) {
        Ok((script, types)) => {
            let mut out = Vec::new();
            let result = script.run(&mut out, 512);
            println!("ok {types:?} {} {result:?} {out:?}", script.control_words());
            accepted += 1;
        }
        Err(e) => {
            origins += usize::from(e.origins.is_some());
            shapes += usize::from(e.shape.is_some());
            println!("error {e:?}");
            rejected += 1;
        }
    };
    for decl in [
        "",
        "my call x = x",
        "my call (x:int) = x + 1",
        "my call = 1",
        "my call x = {say x; x}",
        "mod m:\n    pub call x = x\nuse m::call",
        "mod m:\n    pub id x = x\nuse m::id as call",
    ] {
        for scope in [
            "",
            r"my call = \x -> x;",
            "my call = false;",
            "my alias = call; my call = alias;",
        ] {
            for tail in [
                "call 2",
                "call(true)",
                "call (call 2)",
                "call 1 2",
                "(call 2, call false)",
                "my n:int = call false; n",
                "my n = call 2; n 1",
            ] {
                check(format!("{decl}\nour f() = {{ {scope} {tail} }}\nf()"));
            }
        }
    }
    for src in [
        "my apply x k = k x\nour f x = {my n = apply(x, do); n}\nf 2",
        "my apply f = {my $x=1; f &x}\n{my &x=apply do; &x=42; $x}",
        "my apply x k = k x\n{my n = apply(1,do); my m = apply(n,do); m}",
        "my call x = x\nour f call = call 4\nf call",
        "my ok x = x\nok 1",
        "my err x = x\nerr true",
        "true 1",
        "false 1",
        "mod m:\n    pub call x = x\nm::call 3",
        "my call x = x\nour f = call 1\nmy call x = x + 1\n(f,call 2)",
        "our f x = call x\nmy call x = x\nf 7",
        "my call (x:int) = x\nour f() = call ((false))\nf()",
    ] {
        check(src.to_owned());
    }
    println!(
        "{accepted} accepted, {rejected} rejected, {origins} with origins, {shapes} with shapes"
    );
}
