//! Total, unguarded arms. Only the action flows through subtraction.
//! The ambient parameters are in scope for an inline catch only.
use super::*;

#[derive(Clone)]
pub(in super::super::super) struct Arm {
    pub binding: String,
    pub body: Node,
}
#[derive(Clone)]
pub(in super::super::super) struct Clause {
    pub key: (u64, u64),
    pub arm: Arm,
    pub k: String,
    pub payload: Bound,
    pub reply: Bound,
}
#[derive(Clone)]
pub(in super::super::super) struct Handler {
    pub input: Option<Bound>,
    pub value: Option<Arm>,
    pub operations: Vec<Clause>,
}

pub(super) struct Dot {
    pub name: String,
    pub owner: usize,
    pub site: u32,
    pub action: Id,
    pub value: Id,
    pub now: Id,
    pub result: Id,
}

impl Source<'_, '_> {
    pub(super) fn catch(&mut self, n: &Node, now: Id) -> Option<Id> {
        let [target, block] =
            super::super::super::super::children(n, [K::CatchScrutinee, K::CatchBlock]).ok()?;
        let h = self.d.effects.catalog.inline_handler(&block)?;
        let action = self.g.row();
        let value = self.expr(&one(&target, K::OperatorChain).ok()?, action)?;
        self.handle(h, action, value, now, true)
    }

    pub(super) fn handle(
        &mut self,
        h: Handler,
        action: Id,
        value: Id,
        now: Id,
        inline: bool,
    ) -> Option<Id> {
        if let Some(b) = h.input {
            self.g.require(value, b);
        }
        let result = self.g.port();
        let context = if inline {
            self.params.clone()
        } else {
            HashMap::new()
        };
        if let Some(arm) = h.value {
            let mut env = context.clone();
            bind(&mut env, arm.binding, value);
            let v = self.arm(&env, &arm.body, now)?;
            self.g.flow(v, result);
        } else {
            self.g.flow(value, result);
        }
        let mut handled = Vec::new();
        for clause in h.operations {
            if handled.contains(&clause.key) {
                return None;
            }
            handled.push(clause.key);
            let mut env = context.clone();
            bind(&mut env, clause.arm.binding, self.g.literal(clause.payload));
            let reply = self.g.port();
            self.g.require(reply, clause.reply);
            // k returns the raw result. Reapplying the handler here
            // would incorrectly erase a second request of the same key.
            bind(&mut env, clause.k, self.g.arrow(reply, value, action));
            let out = self.arm(&env, &clause.arm.body, now)?;
            self.g.flow(out, result);
        }
        self.g.residual(action, handled, now);
        Some(result)
    }

    fn arm(&mut self, params: &HashMap<String, Id>, body: &Node, now: Id) -> Option<Id> {
        let mut nested = Source {
            d: self.d,
            params,
            locals: self.locals,
            g: self.g,
            dots: self.dots,
            in_arm: true,
            owner: self.owner,
            schedule: self.schedule,
        };
        nested.expr(body, now)
    }
}

fn bind(env: &mut HashMap<String, Id>, name: String, id: Id) {
    if name != "_" {
        env.insert(name, id);
    }
}

// Select only after the receiver's value and row have settled. Every
// selection in a wave sees the same graph and none can justify itself.
pub(super) fn resolve(
    d: &Driver<'_>,
    locals: &HashMap<*const Definition, Id>,
    g: &mut Graph,
    mut dots: Vec<Dot>,
    schedule: &mut Schedule,
) -> Option<()> {
    while !dots.is_empty() {
        let mut solved = g.clone();
        if !solved.solve()? {
            return None;
        }
        let mut pending = Vec::new();
        let mut selected = Vec::new();
        for dot in dots {
            if let Some(h) = schedule.frozen.get(&dot.site) {
                selected.push((dot, h.clone()));
                continue;
            }
            if !solved.effect_receiver(dot.value) {
                pending.push(dot);
                continue;
            }
            let parents = solved.known(dot.action, &d.effects.catalog);
            if let Some(h) = d
                .effects
                .catalog
                .inferred_method(&dot.name, parents.into_iter())
            {
                schedule.frozen.insert(dot.site, h.clone());
                selected.push((dot, h));
            } else {
                pending.push(dot);
            }
        }
        if selected.is_empty() {
            return None;
        }
        for (dot, h) in selected {
            let mut source = Source {
                d,
                params: &HashMap::new(),
                locals,
                g,
                dots: &mut pending,
                in_arm: true,
                owner: dot.owner,
                schedule,
            };
            let out = source.handle(h, dot.action, dot.value, dot.now, false)?;
            g.flow(out, dot.result);
        }
        dots = pending;
    }
    Some(())
}
