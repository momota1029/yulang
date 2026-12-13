//! Select once per receiver. A chosen method is applied explicitly at
//! every exit, including exits with no matching request of their own.
use super::super::Draft as Expr;
use super::{Cause, Diagnostic, Methods, Node, error, identifier, unknown};
use crate::{
    effect::{
        Mark,
        infer::{self, Summary},
    },
    method::{Selection, Target},
    recursive::branch::action::{Action, Closed, Error},
};

pub(in super::super) enum Pending {
    Local(Action, Node),
    Sequence {
        first: Expr,
        rest: Vec<(Mark, bool)>,
    },
    Consumer {
        target: usize,
        arg: Expr,
        steps: Vec<Step>,
        site: Node,
    },
}

pub(in super::super) struct Step {
    pub choice: Choice,
    pub site: Node,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(in super::super) enum Choice {
    Explicit(u64),
    Dot(u64),
}

#[derive(Clone, Copy)]
pub(in super::super) enum Pick {
    Act(u64),
    Role(usize, u64),
}

impl Methods {
    pub(super) fn choose(&self, s: &Summary, step: &Step) -> Result<Pick, Diagnostic> {
        match step.choice {
            Choice::Explicit(id) => Ok(Pick::Act(id)),
            Choice::Dot(name) => match Action::select(s, &self.scope, name, |_| []) {
                Selection::Unique(Target::Effect(_, id)) => Ok(Pick::Act(id)),
                Selection::Unique(Target::Role(r, name)) => {
                    self.roles.choose(s, r, name, &step.site)
                }
                Selection::Ambiguous => {
                    Err(error(&step.site, Cause::Ambiguous(identifier(&step.site)?)))
                }
                _ => Err(unknown(&step.site)),
            },
        }
    }

    pub(in super::super) fn resolve(
        &self,
        mut s: Summary,
        steps: &[Step],
        site: &Node,
    ) -> Result<Vec<Pick>, Diagnostic> {
        let mut ids = Vec::with_capacity(steps.len());
        for step in steps {
            let id = self.choose(&s, step)?;
            s = match id {
                Pick::Act(d) => {
                    let h = &self.bodies[d as usize];
                    infer::apply_handler(s, &h.ops, &h.values, |p| h.permit.allows(p))
                        .map_err(|_| error(&step.site, Cause::InvalidHandler))?
                }
                Pick::Role(k, name) => infer::apply_value(s, self.roles.body(k, name))
                    .map_err(|_| error(&step.site, Cause::InconsistentTypes))?,
            };
            ids.push(id);
        }
        if let Some(m) = s.row.into_iter().min_by_key(|m| (m.parent, m.op)) {
            return Err(error(site, Cause::Unhandled(m)));
        }
        Ok(ids)
    }

    pub(in super::super) fn install(
        &self,
        a: Action,
        id: Pick,
        site: &Node,
    ) -> Result<Action, Diagnostic> {
        let id = match id {
            Pick::Role(k, name) => {
                return a
                    .then(self.roles.body(k, name))
                    .map_err(|_| error(site, Cause::InconsistentTypes));
            }
            Pick::Act(d) => d,
        };
        let h = &self.bodies[id as usize];
        a.install(h.ops.clone(), h.values.clone(), &|_, p| h.permit.allows(p))
            .map_err(|_| error(site, Cause::InvalidHandler))
    }
}

pub(in super::super) fn close(a: Action, fuel: usize, site: &Node) -> Result<Closed, Diagnostic> {
    a.close(fuel).map_err(|e| {
        error(
            site,
            match e {
                Error::Unhandled(m) => Cause::Unhandled(m),
                _ => Cause::InvalidHandler,
            },
        )
    })
}
