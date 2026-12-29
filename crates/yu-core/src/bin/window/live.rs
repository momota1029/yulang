//! One optional pair of live.yu and rules.yu per window. The program asks
//! for a refresh at frame boundaries, never from inside a rule invocation.
mod preview;

use preview::Preview;
pub(crate) use preview::serve;
use std::{
    fs::File,
    io::{self, Read},
    path::Path,
    time::{Duration, Instant},
};

type Sources = (String, String);
const INTERVAL: Duration = Duration::from_millis(150);

#[derive(Default)]
pub(super) struct Watch {
    directory: String,
    last: Option<(Instant, Result<Sources, String>)>,
    state: State,
    revision: u64,
    active: Option<(u64, Preview)>,
    previous: Option<(u64, Preview)>,
}

#[derive(Default)]
enum State {
    #[default]
    Editing,
    Compiling(Instant, Preview),
    Live,
    Error,
}

impl Watch {
    pub(super) fn poll(&mut self, directory: &str) -> String {
        if self.directory != directory {
            *self = Self {
                directory: directory.into(),
                ..Self::default()
            };
        }
        let now = Instant::now();
        if self
            .last
            .as_ref()
            .is_none_or(|(at, _)| now.duration_since(*at) >= INTERVAL)
        {
            let snapshot = read_pair(Path::new(directory)).map_err(|e| e.to_string());
            if let Err(error) = self.observe(now, snapshot) {
                self.state = State::Error;
                self.report(&error);
            }
        }
        let label = match self.state {
            State::Editing | State::Compiling(..) => "Checking",
            State::Live => "Live",
            State::Error => "Error",
        };
        format!("{label} {}", self.current())
    }

    fn current(&self) -> u64 {
        self.active.as_ref().map_or(0, |(n, _)| *n)
    }

    fn report(&self, error: &str) {
        eprintln!(
            "watch {}: {error}, using revision {}",
            self.directory,
            self.current()
        );
    }

    fn observe(&mut self, now: Instant, snapshot: Result<Sources, String>) -> Result<(), String> {
        // Two identical samples handle both rename-on-save and truncate
        // followed by a write. A newer edit drops any unfinished preview.
        if self.last.as_ref().is_none_or(|(_, s)| s != &snapshot) {
            self.last = Some((now, snapshot.clone()));
            self.state = State::Editing;
            return snapshot.map(|_| ());
        }
        self.last.as_mut().unwrap().0 = now;
        match &self.state {
            State::Editing => {
                let next = Preview::start(snapshot?).map_err(|e| e.to_string())?;
                self.state = State::Compiling(now, next);
            }
            State::Compiling(_, next) if next.ready()? => {
                let State::Compiling(_, next) = std::mem::replace(&mut self.state, State::Live)
                else {
                    unreachable!()
                };
                self.revision += 1;
                self.previous = self.active.replace((self.revision, next));
                eprintln!("watch {}: live revision {}", self.directory, self.revision);
            }
            State::Compiling(start, _) if now.duration_since(*start) > Duration::from_secs(30) => {
                return Err("preview check timed out".into());
            }
            _ => (),
        }
        Ok(())
    }

    pub(super) fn call(&mut self, request: &str) -> String {
        if request.len() > 1024 || request.trim().is_empty() || request.contains(['\r', '\n']) {
            return String::new();
        }
        while let Some((_, preview)) = &self.active {
            match preview.call(request) {
                Ok(value) => return value.to_string(),
                Err(error) => {
                    self.active = self.previous.take();
                    if matches!(self.state, State::Live) {
                        self.state = State::Error;
                    }
                    self.report(error);
                }
            }
        }
        String::new()
    }
}

fn read_pair(dir: &Path) -> io::Result<Sources> {
    let read = |name| {
        let path = dir.join(name);
        if !path.is_file() {
            return Err(io::Error::other(format!(
                "expected file {}",
                path.display()
            )));
        }
        let mut text = String::new();
        const MAX: u64 = 64 * 1024;
        File::open(path)?.take(MAX + 1).read_to_string(&mut text)?;
        if text.len() > MAX as usize {
            return Err(io::Error::other(format!("{name} exceeds 64 KiB")));
        }
        Ok(text)
    };
    Ok((read("live.yu")?, read("rules.yu")?))
}
