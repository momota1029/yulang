//! One standard prelude per request, same as the CLI. Keep process,
//! disk input, prelude construction and JSON outside the timed interval.
use std::{
    fs,
    io::{self, BufRead},
    path::Path,
    sync::Arc,
};
use yu_core::{census_probe, effect::nominal::syntax::Prelude};

fn main() {
    for file in io::stdin().lock().lines() {
        let file = file.unwrap();
        let path = Path::new(&file);
        let text: Arc<str> = fs::read_to_string(path).unwrap().into();
        let prelude = Prelude::standard().unwrap();
        census_probe::start();
        let result = prelude.inspect_at(text, Some(path));
        let stats = census_probe::stop();
        let output = match result {
            Ok((_, types)) => Ok(types
                .into_iter()
                .map(|(n, t)| format!("{n}: {}\n", t.as_deref().unwrap_or("…")))
                .collect::<String>()),
            Err(e) => {
                let source = e.source.as_deref().unwrap_or(path);
                Err(format!("{}:{:?}: {}", source.display(), e.range, e.summary()))
            }
        };
        println!("{}", serde_json::to_string(&(output, stats)).unwrap());
    }
}
