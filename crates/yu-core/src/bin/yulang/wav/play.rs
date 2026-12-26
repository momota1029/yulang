//! The playback callback never reads or evaluates source. A failed edit
//! leaves the last good mix in the callback, ready for the next pass.
use super::{device::Output, mix};
use std::{fs, process::ExitCode, thread, time::Duration};

pub(in super::super) struct Take<'a> {
    pub name: &'a str,
    pub source: &'a str,
    pub commands: &'a mut Vec<Vec<u8>>,
}

const HELP: &str = "usage: yulang play FILE [--watch] [-- ARG...]
Play once on the default audio output. With --watch, loop and re-evaluate
the entry file when its contents change. Stop with Ctrl+C.";

pub(in super::super) fn run(mut args: std::vec::IntoIter<String>) -> Result<ExitCode, String> {
    let mut watch = false;
    let mut file = None;
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--" => break,
            "--help" | "-h" => {
                println!("{HELP}");
                return Ok(ExitCode::SUCCESS);
            }
            "--watch" if !watch => watch = true,
            s if s.is_empty() || s.starts_with('-') || file.is_some() => return Err(HELP.into()),
            _ => file = Some(arg),
        }
    }
    let name = file.ok_or(HELP)?;
    let read = || fs::read_to_string(&name).map_err(|e| format!("{name}: {e}"));
    let render = |source: &str| {
        let mut commands = Vec::new();
        let take = Take {
            name: &name,
            source,
            commands: &mut commands,
        };
        let _ = super::super::invoke(args.clone(), Some(take))?;
        mix(&commands)
    };
    let mut last = read()?;
    let first = render(&last)?;
    let output = Output::start(first, watch).map_err(|e| format!("play: {e}"))?;
    if watch {
        eprintln!("playing {name} in a loop; watching for changes (Ctrl+C to stop)");
    }
    let mut error = None;
    while output.status()? {
        thread::sleep(Duration::from_millis(if watch { 150 } else { 10 }));
        if !watch {
            continue;
        }
        match read() {
            Err(message) => {
                if error.as_ref() != Some(&message) {
                    eprintln!("{message}");
                }
                error = Some(message);
            }
            Ok(next) => {
                error = None;
                if next == last {
                    continue;
                }
                // Editors may truncate and then refill a file, or replace it
                // by renaming. Do not run a still changing snapshot.
                thread::sleep(Duration::from_millis(80));
                if read().as_ref() != Ok(&next) {
                    continue;
                }
                last = next;
                let result = render(&last);
                if read().as_ref() != Ok(&last) {
                    continue;
                }
                match result {
                    Ok(track) => {
                        output.replace(track)?;
                        eprintln!("queued {name} for the next loop");
                    }
                    Err(e) => eprintln!("{e}\nplay: keeping the previous performance"),
                }
            }
        }
    }
    Ok(ExitCode::SUCCESS)
}
