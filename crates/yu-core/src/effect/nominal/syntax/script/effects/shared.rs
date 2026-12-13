//! §4.7. One register window per complete first-order scheme. A call
//! passes live arguments in declaration order. Opaque arguments have
//! already been evaluated by ordinary application before we reach here.
use super::super::{
    bindings::Definition,
    poly::{Output, Scheme},
};
use super::*;
use crate::recursive::branch::handlers::Call;

pub(super) struct Entry {
    owner: usize,
    first: usize,
    body: Node,
    depth: usize,
    requests: Option<Rc<[Occurrence]>>,
    recursive: Vec<usize>,
}

impl Driver<'_> {
    pub(in super::super) fn define_shared(&mut self, f: &Definition) -> Check<()> {
        let Some(scheme) = &f.scheme else {
            return Ok(());
        };
        // A new name can refer to a previously declared procedure.
        if scheme.entry.get().is_some() {
            return Ok(());
        }
        let owner = self.steps.len();
        let first = self.cells.len();
        let start = self.effects.sends.len();
        let index = self.effects.shared.len();
        scheme.entry.set(index).map_err(|_| unsupported(&f.body))?;
        self.effects.shared.push(Entry {
            owner,
            first,
            body: f.body.clone(),
            depth: self.depth + 1,
            requests: None,
            recursive: Vec::new(),
        });
        self.steps.push(Step::Jump(usize::MAX));
        let mut env = Env::at(f.position);
        let mut projected = None;
        for (i, arg) in scheme.args.iter().enumerate() {
            let x = match arg.live {
                Some(b) => self.live_cell(b),
                None => {
                    let id = self.effects.next_local;
                    self.effects.next_local += 1;
                    if matches!(scheme.result, Output::Project(j) if i==j) {
                        projected = Some(id)
                    }
                    Data::Abstract(id)
                }
            };
            env.insert(arg.name.clone(), x);
        }
        let result = self.call_body(&mut env, &f.body)?;
        // Each register used for the result must belong to the procedure,
        // including when the expression denotes a global or a literal.
        let value = match (scheme.result, result) {
            (Output::Live(b), Data::Never(_)) => self.fresh_port(Ty::Scalar(b)).slot().unwrap(),
            (Output::Live(_), v) => {
                let r = self.expect(v, f.result.as_ref().unwrap(), &f.body)?;
                let e = r.scalar(&f.body)?.1;
                let i = self.cells.len();
                self.push(e, Event::Private);
                i
            }
            (Output::Project(_), v) => {
                if !matches!(v, Data::Never(_))
                    && !matches!(v,Data::Abstract(j) if Some(j)==projected)
                {
                    return Err(mismatch(&f.body));
                }
                // The value itself stays at its caller. Only the return
                // address and a unit witness travel through the VM.
                self.fresh_port(Ty::Scalar(Base::Bool)).slot().unwrap()
            }
        };
        self.emit_control(Control::Yield(owner));
        let limit = self.cells.len();
        self.steps[owner] = Step::Handler(Box::new(Control::Procedure(Code {
            snapshot: true,
            first,
            body_end: limit,
            limit,
            extent: limit,
            value: Some(value),
            out: None,
            after: self.steps.len(),
            clauses: Vec::new(),
        })));
        let mut requests = self.effects.sends.split_off(start);
        let entry = &mut self.effects.shared[index];
        // A request confined to the base case can occur at most
        // once even through an unbounded sequence of recursive calls.
        if !requests.is_empty()
            && graph::Graph::multiple(
                owner,
                &self.steps,
                &self.effects.routes,
                &requests,
                entry.recursive.drain(..),
            )
        {
            for q in &mut requests {
                q.repeats = true;
            }
        }
        entry.requests = Some(requests.into());
        Ok(())
    }

    fn live_cell(&mut self, b: Base) -> Data {
        let ty = Ty::Scalar(b);
        self.fresh_port(ty).data(Some(ty))
    }

    pub(in super::super) fn call_shared(
        &mut self,
        index: usize,
        scheme: &Scheme,
        local: &Env,
        site: &Node,
    ) -> Check<Data> {
        let entry = &mut self.effects.shared[index];
        let owner = entry.owner;
        let first = entry.first;
        let requests = entry.requests.clone();
        // Under a new delimiter a recursive call needs a row that
        // we haven't finished inferring yet.
        if requests.is_none() && !self.effects.active.is_empty() {
            return Err(unsupported(site));
        }
        // ScriptTail.parallel. The projected result still needs a
        // proof of identity at this call, so only transfer live results.
        let tail = requests.is_none()
            && self.depth == entry.depth
            && matches!(scheme.result, Output::Live(_))
            && tail::result_position(site, &entry.body);
        let mut args = Vec::new();
        for input in &scheme.args {
            if input.live.is_some() {
                let x = local.get(&input.name).ok_or_else(|| unsupported(site))?;
                let to = first + args.len();
                let from = if tail {
                    self.stage_argument(x.clone(), to, site)?
                } else {
                    self.slot(x.clone().scalar(site)?.1)
                };
                args.push((to, from));
            }
        }
        if tail {
            self.steps
                .extend(args.into_iter().map(|(to, from)| Step::Set { to, from }));
            self.steps.push(Step::Jump(owner + 1));
            return Ok(Data::Never(None));
        }
        let dest = self.cells.len();
        let result = match scheme.result {
            Output::Live(b) => self.live_cell(b),
            Output::Project(i) => {
                self.live_cell(Base::Bool);
                local.get(&scheme.args[i].name).unwrap().clone()
            }
        };
        let mut hidden = std::collections::BTreeSet::new();
        if requests.is_none() {
            self.effects.shared[index].recursive.push(self.steps.len());
        }
        if let Some(events) = requests {
            for event in events.iter() {
                let parent = self.effects.catalog.ops[event.operation].mark.parent;
                let mut q = event.clone();
                q.pc = self.steps.len();
                q.site = site.clone();
                let mut skip = Vec::new();
                hidden.extend(
                    self.effects
                        .denied_callers(local, parent)
                        .map(|id| (event.operation, id)),
                );
                for &id in &self.effects.active {
                    if self.effects.parents[&id].contains(&parent)
                        && !local.visible.admits(id, parent)
                    {
                        hidden.insert((event.operation, id));
                        skip.push(id);
                    }
                }
                q.hidden = skip.into();
                self.effects.sends.push(q);
            }
        }
        self.emit_control(Control::Invoke(Call {
            owner,
            args,
            dest,
            between: Vec::new(),
            hidden: hidden.into_iter().collect(),
        }));
        Ok(result)
    }
}

#[cfg(test)]
mod tests {
    use super::super::super::Flow;
    use super::*;

    #[test]
    fn one_window_across_recursive_and_external_instantiations() {
        let src = include_str!("../../../../../../../../examples/playground/polymorphic-depth.yu");
        let code = Prelude::standard()
            .unwrap()
            .compile_script(src.into())
            .unwrap();
        let Flow::Control { steps, .. } = code.flow else {
            panic!()
        };
        let mut bodies = Vec::new();
        let mut calls = Vec::new();
        for (pc, step) in steps.iter().enumerate() {
            let Step::Handler(op) = step else { continue };
            match op.as_ref() {
                Control::Procedure(_) => bodies.push(pc),
                Control::Invoke(call) => {
                    assert_eq!(call.args.len(), 1);
                    calls.push(call.owner);
                }
                _ => (),
            }
        }
        assert_eq!(bodies.len(), 1);
        assert_eq!(calls, [bodies[0]; 4]);
    }
}
