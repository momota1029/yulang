//! An operation's dense column is independent of its source location.
//! Forwarding restores the return PC, including the original call site.
//! No host state or permission is saved in a continuation.
use super::*;
use std::{io::Write, rc::Rc};
use value::{Elements, Instance, V};

#[derive(Default)]
pub(super) struct Table {
    pub actions: rustc_hash::FxHashMap<usize, Action>,
    pub sites: rustc_hash::FxHashMap<usize, host::Location>,
}

pub(super) enum Action {
    Arguments,
    Clock(Arc<Structure>),
}

pub(super) trait Provider {
    fn write(&mut self, text: &str) -> Run<()>;
    fn serve(&mut self, action: &Action, site: Option<&host::Location>, payload: V) -> Run<V>;
}

pub(super) struct Invocation<'a> {
    out: &'a mut dyn Write,
    host: Host,
    arguments: &'a [String],
    argv: Option<V>,
    failure: Option<RunError>,
}

impl<'a> Invocation<'a> {
    pub(super) fn new(out: &'a mut dyn Write, host: Host, arguments: &'a [String]) -> Self {
        Self {
            out,
            host,
            arguments,
            argv: None,
            failure: None,
        }
    }

    // The machine stops on its first failed request. Retain the original
    // error including a possible partial write to the output stream.
    fn checked<T>(&mut self, result: Result<T, RunError>) -> Run<T> {
        result.map_err(|e| {
            self.failure = Some(e);
            Invalid
        })
    }

    pub(super) fn finish(self, result: Run<Vec<u8>>) -> Result<(), RunError> {
        if let Some(error) = self.failure {
            return Err(error);
        }
        result.map(|_| ()).map_err(|e| match e {
            RuntimeError::Abort(s) => RunError::Abort(s),
            RuntimeError::Depth => RunError::Timeout,
            RuntimeError::Invalid | RuntimeError::Unhandled(_) => RunError::InvalidImage,
        })
    }
}

impl Provider for Invocation<'_> {
    fn write(&mut self, text: &str) -> Run<()> {
        let result = self.host.write(&mut self.out, text);
        self.checked(result)
    }

    fn serve(&mut self, action: &Action, site: Option<&host::Location>, payload: V) -> Run<V> {
        match (action, payload) {
            (Action::Arguments, V::Unit) => {
                self.checked(self.host.allow_arguments(site))?;
                Ok(self
                    .argv
                    .get_or_insert_with(|| {
                        if self.arguments.is_empty() {
                            return V::Empty;
                        }
                        let args = self
                            .arguments
                            .iter()
                            .map(|s| V::pack(Value::Text(s.as_str().into())))
                            .collect();
                        V::list(args, Elements::Plain)
                    })
                    .clone())
            }
            (Action::Clock(layout), V::Unit) => {
                let ns = self.checked(self.host.clock(site))?;
                Ok(V::Struct(
                    Rc::new(Instance {
                        layout: layout.clone(),
                        fields: vec![V::pack(Value::Num(ns))],
                    }),
                    false,
                ))
            }
            _ => Err(Invalid),
        }
    }
}
