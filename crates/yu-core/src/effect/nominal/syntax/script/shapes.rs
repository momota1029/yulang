//! Replay completed drawing requests of the bundled paper template only.
//! A key contains all arguments of math_job::shape. The drawing cursor is
//! separate so equal formulas can still allocate distinct sequential ids.
//! The font and mtext tables are common to a run and compared once, exactly.
use super::{Host, RunError};
use crate::recursive::branch::handlers::ShapeOp;
use std::{collections::HashMap, io, sync::Arc};

mod drawing;
use drawing::Drawing;

#[derive(Default)]
pub(super) struct Cache {
    inputs: Vec<String>,
    entries: HashMap<Box<str>, Drawing>,
    bytes: usize,
    #[cfg(test)]
    hits: usize,
}

const MAX_BYTES: usize = 32 << 20;
const MAX_ENTRIES: usize = 65536;
const MAX_INPUT: usize = 4 << 20;
const MAX_FORMULA: usize = 1 << 20;

pub(super) struct Run<'a, W> {
    host: Host,
    pub(super) out: &'a mut W,
    cache: Option<&'a mut Cache>,
    // Never keep an unfinished request across an abort or editor revision.
    pending: Option<(Box<str>, usize, String)>,
}

impl<'a, W: io::Write> Run<'a, W> {
    pub fn new(host: Host, out: &'a mut W, cache: Option<&'a mut Cache>, args: &[String]) -> Self {
        let mut cache = cache.filter(|_| {
            host == Host::Preview
                && args.first().is_some_and(|a| a == "--flow")
                && args.len() <= 131072
                && args.iter().map(String::len).sum::<usize>() <= MAX_INPUT
        });
        if let Some(c) = cache.as_deref_mut()
            && (c.inputs != args || c.bytes >= MAX_BYTES || c.entries.len() >= MAX_ENTRIES)
        {
            *c = Cache {
                inputs: args.to_vec(),
                ..Cache::default()
            };
        }
        Self {
            host,
            out,
            cache,
            pending: None,
        }
    }

    pub fn write(&mut self, text: &str) -> Result<(), RunError> {
        self.pending = None;
        self.host.write(self.out, text)
    }

    pub fn command(&mut self, line: &str) -> Result<(), RunError> {
        self.host.write(self.out, line)?;
        self.host.write(self.out, "\n")?;
        if let Some((_, _, buf)) = &mut self.pending {
            if buf.len() + line.len() >= MAX_FORMULA {
                self.pending = None;
            } else {
                buf.push_str(line);
                buf.push('\n');
            }
        }
        Ok(())
    }

    pub fn request(&mut self, action: ShapeOp, value: &str) -> Result<Arc<str>, RunError> {
        let Some(c) = self.cache.as_deref_mut() else {
            return Ok("".into());
        };
        match action {
            ShapeOp::Recall => {
                self.pending = None;
                let Some((first, key)) = value.split_once(' ') else {
                    return Ok("".into());
                };
                let Ok(first) = first.parse::<usize>() else {
                    return Ok("".into());
                };
                if let Some(old) = c.entries.get(key)
                    && let Some((trace, answer)) = old.at(first)
                {
                    self.host.write(self.out, &trace)?;
                    #[cfg(test)]
                    {
                        c.hits += 1;
                    }
                    return Ok(answer);
                }
                if c.entries.len() < MAX_ENTRIES
                    && c.bytes < MAX_BYTES
                    && value.len() <= MAX_FORMULA
                {
                    self.pending = Some((key.into(), first, String::new()));
                }
            }
            ShapeOp::Remember => {
                if let Some((key, first, trace)) = self.pending.take()
                    && value.len() <= MAX_FORMULA
                    && !value.is_empty()
                {
                    c.bytes += key.len() + trace.len() + value.len();
                    c.entries.insert(
                        key,
                        Drawing {
                            first,
                            commands: trace.into_boxed_str(),
                            answer: value.into(),
                        },
                    );
                }
            }
        }
        Ok("".into())
    }
}

#[test]
fn only_finished_traces_with_identical_tables_survive() {
    use ShapeOp::*;
    let mut c = Cache::default();
    let mut out = Vec::new();
    let args = ["--flow".into(), "--mtext".into(), "A".into()];
    let key = "0 glyph";
    let answer = "1\t0\t10\t5\t2\t-1\t";
    {
        let mut run = Run::new(Host::Preview, &mut out, Some(&mut c), &args);
        assert!(run.request(Recall, key).unwrap().is_empty());
        run.command("blank").unwrap();
        run.request(Remember, answer).unwrap();
        assert!(run.request(Recall, "1 incomplete").unwrap().is_empty());
        run.command("blank").unwrap();
    }
    out.clear();
    {
        let mut run = Run::new(Host::Preview, &mut out, Some(&mut c), &args);
        assert!(run.request(Recall, "1 incomplete").unwrap().is_empty());
        assert_eq!(&*run.request(Recall, key).unwrap(), answer);
        assert_eq!(
            &*run.request(Recall, "7 glyph").unwrap(),
            "8\t7\t10\t5\t2\t-1\t"
        );
    }
    assert_eq!(out, b"blank\nblank\n");
    assert_eq!(c.hits, 2);
    let changed = ["--flow".into(), "--mtext".into(), "B".into()];
    for (host, input) in [
        (Host::Native, &args),
        (Host::Preview, &changed),
        (Host::Preview, &args),
    ] {
        let mut run = Run::new(host, &mut out, Some(&mut c), input);
        assert!(run.request(Recall, key).unwrap().is_empty());
    }
}
