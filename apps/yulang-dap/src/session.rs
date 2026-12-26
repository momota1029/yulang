use crate::{
    command,
    inspect::Pause,
    source::Source,
    wire::{Connection, Console},
};
use serde_json::{Value, json};
use std::io;
use yu_core::effect::nominal::syntax::script::{
    RunError,
    cps::{DebugProgram, DebugStop},
};

pub struct Session<'a> {
    wire: &'a Connection,
    source: Source,
    mode: Mode,
    running: bool,
    no_debug: bool,
    next_id: usize,
    paging: bool,
}

enum Mode {
    Continue,
    Entry,
    Pause,
    Step { max_depth: usize },
}

pub enum Action {
    Stay,
    Resume,
    End { disconnect: bool },
}

impl<'a> Session<'a> {
    pub fn new(wire: &'a Connection, source: Source, args: &Value, paging: bool) -> Self {
        Self {
            wire,
            source,
            mode: if args["stopOnEntry"] == true {
                Mode::Entry
            } else {
                Mode::Continue
            },
            running: false,
            no_debug: args["noDebug"] == true,
            next_id: 1,
            paging,
        }
    }

    pub fn run(&mut self, program: DebugProgram, args: &[String]) -> io::Result<()> {
        self.running = true;
        let mut outcome = Ok(Action::Stay);
        let mut out = Console(self.wire);
        let result = program.run(&mut out, 131_072, args, |stop| {
            outcome = self.visit(stop);
            matches!(outcome, Ok(Action::Stay | Action::Resume))
        });
        match outcome {
            Ok(Action::End { disconnect }) => return self.finish(None, disconnect),
            Err(e) if e.kind() == io::ErrorKind::UnexpectedEof => return Ok(()),
            Err(e) => return Err(e),
            _ => (),
        }
        let code = match result {
            Ok(()) => 0,
            Err(error) => {
                let message = match error {
                    RunError::Abort(s) => s.to_string(),
                    RunError::Timeout => "call depth exceeded".into(),
                    RunError::InvalidImage => "invalid code image".into(),
                    RunError::Io(e) => return Err(e),
                };
                self.wire.event(
                    "output",
                    json!({"category":"stderr", "output":format!("{message}\n")}),
                )?;
                1
            }
        };
        self.finish(Some(code), false)
    }

    fn visit(&mut self, stop: Option<DebugStop<'_, '_>>) -> io::Result<Action> {
        while let Some(request) = self.wire.poll()? {
            if let end @ Action::End { .. } = self.request(&request, None)? {
                return Ok(end);
            }
        }
        let Some(stop) = stop.filter(|_| !self.no_debug) else {
            return Ok(Action::Stay);
        };
        let reason = match self.mode {
            Mode::Pause => "pause",
            Mode::Entry => "entry",
            _ if self.source.hit(stop.offset()) => "breakpoint",
            Mode::Step { max_depth } if stop.depth() <= max_depth => "step",
            _ => return Ok(Action::Stay),
        };
        let mut pause = Pause::new(stop, self.next_id, self.paging)?;
        self.wire.event(
            "stopped",
            json!({"reason":reason,"threadId":1,"allThreadsStopped":true}),
        )?;
        while let Some(request) = self.wire.receive()? {
            match self.request(&request, Some(&mut pause))? {
                Action::Stay => (),
                action => {
                    self.next_id = pause.next_id();
                    return Ok(action);
                }
            }
        }
        Err(io::ErrorKind::UnexpectedEof.into())
    }

    pub fn request(
        &mut self,
        request: &Value,
        paused: Option<&mut Pause<'_, '_>>,
    ) -> io::Result<Action> {
        let args = &request["arguments"];
        let mut action = Action::Stay;
        let result = match command(request) {
            "disconnect" | "terminate" => {
                action = Action::End {
                    disconnect: command(request) == "disconnect",
                };
                Ok(json!({}))
            }
            "threads" => Ok(json!({"threads":[{"id":1,"name":"Yulang"}]})),
            "setBreakpoints" => self.source.set_breakpoints(args),
            "setExceptionBreakpoints" if args["filters"].as_array().is_some_and(Vec::is_empty) => {
                Ok(json!({}))
            }
            _ if !args["threadId"].is_null() && args["threadId"] != 1 => {
                Err("unknown thread".into())
            }
            "pause" if self.running && paused.is_none() && !self.no_debug => {
                self.mode = Mode::Pause;
                Ok(json!({}))
            }
            op @ ("next" | "stepIn" | "stepOut" | "continue") if paused.is_some() => {
                let depth = paused.unwrap().depth;
                self.mode = match op {
                    "stepIn" => Mode::Step {
                        max_depth: usize::MAX,
                    },
                    "next" => Mode::Step { max_depth: depth },
                    "stepOut" if depth > 0 => Mode::Step {
                        max_depth: depth - 1,
                    },
                    _ => Mode::Continue,
                };
                action = Action::Resume;
                Ok(if op == "continue" {
                    json!({"allThreadsContinued":true})
                } else {
                    json!({})
                })
            }
            op => match paused {
                Some(pause) => pause.inspect(&self.source, op, args),
                None => Err(format!("request unavailable while not stopped: {op}")),
            },
        };
        self.wire.reply(request, result)?;
        Ok(action)
    }

    pub fn finish(&self, code: Option<i32>, disconnect: bool) -> io::Result<()> {
        if let Some(code) = code {
            self.wire.event("exited", json!({"exitCode":code}))?;
        }
        self.wire.event("terminated", json!({}))?;
        if !disconnect {
            while let Some(request) = self.wire.receive()? {
                if command(&request) == "disconnect" {
                    self.wire.reply(&request, Ok(json!({})))?;
                    break;
                }
                self.wire.reply(&request, Err("session ended".into()))?;
            }
        }
        Ok(())
    }
}
