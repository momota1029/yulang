// One long-lived process per build. Time checking, then compare observations.
use std::{
    io::{self, BufRead, Write},
    path::Path,
    sync::Arc,
    time::Instant,
};
use yu_core::effect::nominal::syntax::{Prelude, script::editor::Session};

#[global_allocator]
static ALLOCATOR: mimalloc::MiMalloc = mimalloc::MiMalloc;

fn main() {
    Prelude::standard().unwrap();
    let mut session = Session::default();
    let mut stdout = io::stdout().lock();
    writeln!(stdout, "ready").unwrap();
    stdout.flush().unwrap();
    for request in io::stdin().lock().lines() {
        let line = request.unwrap();
        let (round, name) = line.split_once(' ').unwrap();
        let path = Path::new(name);
        let input: Arc<str> = std::fs::read_to_string(path).unwrap().into();
        if round == "0" {
            session = Session::default();
        }
        let start = Instant::now();
        let result = session.analyze(path, input);
        let ns = start.elapsed().as_nanos();
        assert!(result.files.iter().all(|f| f.problems.is_empty()), "{name}");
        let observation = serde_json::to_value(result).unwrap();
        writeln!(stdout, "{ns} {observation}").unwrap();
        stdout.flush().unwrap();
    }
}
