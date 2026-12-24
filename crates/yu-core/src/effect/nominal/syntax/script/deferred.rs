use super::*;
use crate::{
    recursive::branch::deferred::{Body, Capture, Scratch, Session},
    typeset::deferred::{Ask, Evaluate, Query},
};

pub struct DeferredBoxes<'a> {
    script: &'a Script,
    run: Run,
}

struct Run {
    depth: usize,
    scratch: Scratch,
    captures: Vec<Capture>,
}

impl<'a> DeferredBoxes<'a> {
    pub(super) fn new(script: &'a Script, depth: usize) -> Self {
        Self {
            script,
            run: Run {
                depth,
                scratch: Scratch::default(),
                captures: Vec::new(),
            },
        }
    }

    pub(super) fn collect(&mut self) -> Session<'_, '_> {
        Session::Collect(&mut self.run.captures)
    }

    // Only an editor retaining captures needs an identity for this revision.
    #[cfg(all(feature = "pdf", not(target_arch = "wasm32")))]
    pub(crate) fn freeze(self) -> FrozenBoxes {
        FrozenBoxes {
            revision: self
                .script
                .frozen_revision
                .get_or_init(Arc::default)
                .clone(),
            run: self.run,
        }
    }
}

impl Evaluate for DeferredBoxes<'_> {
    fn evaluate(&self, id: usize, ask: &mut Ask<'_>) -> Result<String, String> {
        Replay {
            script: self.script,
            run: &self.run,
        }
        .evaluate(id, ask)
    }
}

/// Owned inputs from one run. No reference to the script, host or manuscript.
#[cfg(all(feature = "pdf", not(target_arch = "wasm32")))]
pub(crate) struct FrozenBoxes {
    revision: Arc<()>,
    run: Run,
}

#[cfg(all(feature = "pdf", not(target_arch = "wasm32")))]
impl FrozenBoxes {
    pub(super) fn bind<'a>(&'a self, script: &'a Script) -> Option<impl Evaluate + 'a> {
        Arc::ptr_eq(&self.revision, script.frozen_revision.get()?).then_some(Replay {
            script,
            run: &self.run,
        })
    }
}

struct Replay<'a> {
    script: &'a Script,
    run: &'a Run,
}

impl Evaluate for Replay<'_> {
    fn evaluate(&self, id: usize, ask: &mut Ask<'_>) -> Result<String, String> {
        let capture = self
            .run
            .captures
            .get(id)
            .ok_or_else(|| format!("unknown deferred computation {id}"))?;
        let mut error = None;
        let result = self.script.code.run_session(
            &self.script.steps,
            self.run.depth,
            self.script.word_calls.as_deref(),
            None,
            Session::Evaluate {
                capture,
                ask,
                error: &mut error,
                scratch: &self.run.scratch,
            },
            |_, _, _| {},
            |_, _| None,
            |i, _| {
                matches!(
                    self.script.publish.get(i?)?,
                    Event::Private | Event::List { .. }
                )
                .then_some(())
            },
        );
        match result {
            Some(Exit::Return(Outcome::Value(Value::Text(text)))) => Ok(text.to_string()),
            Some(Exit::Abort(msg)) => Err(msg.to_string()),
            Some(Exit::Return(Outcome::Timeout)) => {
                Err("deferred computation exceeded call depth".into())
            }
            _ => Err(error.unwrap_or_else(|| "invalid deferred computation".into())),
        }
    }
}

impl Driver<'_> {
    pub(super) fn defer_text(&mut self, env: &Env, build: Data, site: &Node) -> Check<Data> {
        if self.effects.in_box || !self.link.is_some_and(|l| l.uses_typeset()) {
            return Err(error(site, Cause::InvalidHandler));
        }
        let id = self.cells.len();
        let pc = self.steps.len();
        let value = self.store(Base::Int, Expr::Literal(Value::Num(0.into())));
        self.effects.in_box = true;
        let built = self.supply(env, build, Data::unit(), site);
        self.effects.in_box = false;
        let expr = self.scalar_input(built?, site).require(Base::Str, site)?;
        let result = self.slot(expr);
        if self.steps[pc + 1..].iter().any(|step| match step {
            Step::Set { to, .. } => *to <= id,
            Step::Handler(_) | Step::Defer(_) => true,
            _ => false,
        }) || self.publish[id + 1..]
            .iter()
            .any(|event| !matches!(event, Event::Private | Event::List { .. }))
        {
            return Err(error(site, Cause::InvalidHandler));
        }
        // Keep the final initializer separate from any following selection batch.
        let end = self.steps.len() + 1;
        self.steps.push(Step::Jump(end));
        self.steps[pc] = Step::Defer(Box::new(Body {
            id,
            result,
            limit: self.cells.len(),
            end,
            inputs: Box::new([]),
        }));
        Ok(value)
    }

    pub(super) fn layout_query(&mut self, query: Query, arg: Data, site: &Node) -> Check<Data> {
        let input = match query {
            Query::Pages | Query::Here => {
                references::unit(arg, site)?;
                None
            }
            _ => {
                let text = self.scalar_input(arg, site).require(Base::Str, site)?;
                Some(self.slot(text))
            }
        };
        let out = self.cells.len();
        let value = if query == Query::Reference {
            self.store(Base::Str, Expr::Literal(Value::Text("".into())))
        } else {
            self.store(Base::Int, Expr::Literal(Value::Num(0.into())))
        };
        *self.steps.last_mut().unwrap() = Step::Query { query, input, out };
        Ok(value)
    }
}
