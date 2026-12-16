use std::{io::BufRead, time::Instant};
use yu_core::effect::nominal::syntax::Prelude;
fn main() {
    for name in std::io::stdin().lock().lines() {
        let path = name.unwrap();
        let file = std::path::Path::new(&path);
        let src = std::fs::read_to_string(file).unwrap().into();
        let prelude = Prelude::standard().unwrap();
        let t = Instant::now();
        let (image, types) = prelude.inspect_at(src, Some(file)).unwrap();
        let ns = t.elapsed().as_nanos();
        let mut out = vec![];
        let roots = image.run(&mut out, 65536).unwrap();
        println!(
            "{} {:?} {:?} {:?}",
            ns,
            types,
            roots,
            String::from_utf8(out).unwrap()
        );
    }
}
