// One long-lived process per build. Time checking, then compare observations.
use std::{
    io::{self, BufRead, Write},
    path::Path,
    sync::Arc,
    time::Instant,
};
use yu_core::effect::nominal::syntax::{
    Prelude,
    script::{RunInput, RunTarget},
};

#[global_allocator]
static ALLOCATOR: mimalloc::MiMalloc = mimalloc::MiMalloc;

fn main() {
    let lib = Prelude::standard().unwrap();
    let mut stdout = io::stdout().lock();
    writeln!(stdout, "ready").unwrap();
    stdout.flush().unwrap();
    for request in io::stdin().lock().lines() {
        let line = request.unwrap();
        let (mode, name) = line.split_once(' ').unwrap();
        let path = Path::new(name);
        let input: Arc<str> = std::fs::read_to_string(path).unwrap().into();
        let start = Instant::now();
        let (ns, observation) = match mode {
            "inspect" => {
                let result = lib.inspect_at(input, Some(path));
                let ns = start.elapsed().as_nanos();
                let (script, types) = result.unwrap();
                (
                    ns,
                    format!(
                        "{} {:?} {:?}",
                        script.control_words(),
                        types,
                        script.warnings()
                    ),
                )
            }
            "prepare" => {
                let mut measured = None;
                RunInput::standard(&input, Some(path), true, true)
                    .unwrap()
                    .execute(|target| {
                        let ns = start.elapsed().as_nanos();
                        let mut bytes = Vec::new();
                        let engine = match target {
                            RunTarget::Registers(program) => {
                                bytes = program.run(4096).unwrap();
                                "registers"
                            }
                            RunTarget::Script(image, _) => {
                                image.run(&mut bytes, 4096).unwrap();
                                "script"
                            }
                        };
                        measured = Some((ns, format!("{engine} {bytes:?}")));
                        Ok(Vec::new())
                    })
                    .unwrap();
                measured.unwrap()
            }
            _ => panic!("invalid operation"),
        };
        writeln!(stdout, "{ns} {observation:?}").unwrap();
        stdout.flush().unwrap();
    }
}
