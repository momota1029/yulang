//! Compare the mock owner's observed actions with lean/RunTaskLifetime.lean.
//! No user code, sockets, worker threads or system clock are involved.
mod host;
#[cfg(test)]
mod tests;

use host::{Host, Kind, Ticket};
use serde::Deserialize;
use std::{collections::HashSet, io};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Case {
    events: Vec<String>,
    stage: String,
    resumes: usize,
    writes: usize,
    releases: usize,
    drained: bool,
    cancelled: bool,
    exited: bool,
}

impl Case {
    fn check(&self) {
        let mut host = Host::new(1);
        let key = host.submit(0).unwrap();
        for event in &self.events {
            match event.as_str() {
                "notify" => host.notify(key),
                "stale" => host.notify(Ticket {
                    generation: 0,
                    ..key
                }),
                "dispatch" => host.dispatch(),
                "finish" => host.finish(key, true),
                "cancel" => host.cancel(key),
                "checkpoint" => host.checkpoint(key),
                "fail" => host.finish(key, false),
                _ => panic!("unknown event {event}"),
            }
        }
        {
            let log = host.log.borrow();
            let releases = log
                .released
                .iter()
                .filter(|k| **k == Kind::Child(key))
                .count();
            assert_eq!(
                (
                    host.stage(key),
                    log.resumes.len(),
                    log.writes.len(),
                    releases
                ),
                (
                    self.stage.as_str(),
                    self.resumes,
                    self.writes,
                    self.releases
                ),
                "{:?}",
                self.events
            );
        }
        host.drain();
        assert_eq!(host.exited(), self.drained, "{:?}", self.events);
        host.abort();
        assert_eq!(host.exited(), self.cancelled, "{:?}", self.events);
        host.checkpoint(key);
        assert_eq!(host.exited(), self.exited, "{:?}", self.events);
        host.verify_exit();
    }
}

fn main() {
    let mut seen = HashSet::new();
    for line in io::stdin().lines() {
        let case: Case = serde_json::from_str(&line.unwrap()).unwrap();
        assert!(case.events.len() <= 5);
        case.check();
        assert!(seen.insert(case.events), "duplicate trace");
    }
    assert_eq!(seen.len(), (0..=5).map(|i| 7usize.pow(i)).sum::<usize>());
    println!("{} task traces agree", seen.len());
}
