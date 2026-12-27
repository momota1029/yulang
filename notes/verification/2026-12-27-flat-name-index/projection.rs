use yu_core::effect::nominal::syntax::{Prelude, script::Incremental};

fn main() {
    let lib = Prelude::standard().unwrap();
    let mut accepted = 0;
    let mut rejected = 0;
    for word in [
        "any",
        "all",
        "loop",
        "junction",
        "net",
        "server",
        "net_err",
        "file",
        "args",
        "float_rows",
        "hdf5",
        "read_stream",
        "clock",
        "time",
        "config",
        "assert",
        "assertion",
        "assert_eq",
        "math",
        "map",
        "set",
        "parse",
        "process",
        "http",
        "env",
        "json",
        "regex",
        "task",
        "host",
        "char",
        "last",
        "next",
        "redo",
        "Fold",
        "true",
        "false",
        "say",
        "my",
        "our",
        "_",
        "x",
        "xx",
        "été",
        "漢字",
        "é",
        "e\u{301}",
    ] {
        for tail in [
            format!("our {word} p = p"),
            format!("my test {word} = {word}"),
            format!("my test p = {word} p"),
            format!("my test p = {word}\nmy test p = p"),
            format!("my test p = {word}\nmy bad p = missing p"),
            format!("my test p = {word}\nmy field = \"文字列\""),
            format!("my test p = {word} // コメント\n"),
            format!("my test p = {word}\nmy q p = 1e309"),
        ] {
            let mut editor = Incremental::default();
            let mut latest = None;
            let src = format!("our café x = x\nsay (café 2)\n{tail}");
            for text in [
                src.clone(),
                src.replace("2", "17"),
                format!("our added z = z\n{src}"),
            ] {
                let batch = lib.inspect_script(text.as_str().into());
                match editor.inspect_script(text.as_str().into()) {
                    Err(err) => {
                        assert_eq!(Some(err), batch.err(), "{text}");
                        if let Some(old) = latest.as_deref() {
                            assert!(editor.matches_source(old));
                        }
                        rejected += 1;
                    }
                    Ok((got, types)) => {
                        let (expected, other) = batch.unwrap();
                        assert_eq!(types, other, "{text}");
                        assert!(editor.matches_source(&text));
                        let (mut a, mut b) = (vec![], vec![]);
                        assert_eq!(
                            got.run(&mut a, 256).unwrap(),
                            expected.run(&mut b, 256).unwrap(),
                            "{text}"
                        );
                        assert_eq!(a, b, "{text}");
                        latest = Some(text);
                        accepted += 1;
                    }
                }
            }
        }
    }
    println!("accepted={accepted} rejected={rejected}");
}
