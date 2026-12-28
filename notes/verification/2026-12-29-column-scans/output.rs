//! Read one named, self-contained program per input block. Abort payloads
//! and printed numbers participate in the same bytewise comparison.
use std::io::{self, Read};
use yu_core::effect::nominal::syntax::{
    Prelude,
    script::{Host, RunError},
};

fn main() {
    let mut corpus = String::new();
    io::stdin().read_to_string(&mut corpus).unwrap();
    let prelude = Prelude::standard().unwrap();
    for block in corpus.trim_end().split("\n\n") {
        let (id, source) = block.split_once('\n').unwrap();
        let script = prelude
            .compile_script(source.into())
            .unwrap_or_else(|err| panic!("{id} {source}\n{err:?}"));
        let mut output = Vec::new();
        let status = match script.run_with_host(&mut output, 65_536, Host::Preview) {
            Ok(_) => String::from("ok"),
            Err(RunError::Abort(message)) => format!("abort {message}"),
            Err(other) => panic!("{id} {other:?}"),
        };
        let result = String::from_utf8(output).unwrap();
        assert!(status != "ok" || !result.is_empty(), "{id}");
        println!("{id}\t{status}\t{result:?}");
    }
}
