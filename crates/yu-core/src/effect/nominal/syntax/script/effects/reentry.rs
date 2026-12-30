//! §5.3, ScriptEscape.Reentry. A wrapped resume returns any of the
//! handler's final alternatives. Compile calls against the known sites,
//! then add a branch for just the sites produced by later arms.
use super::super::super::branch::condition::SavedGroup;
use super::*;
use crate::recursive::branch::handlers::Closing;
use std::collections::BTreeMap;

mod loops;

#[derive(Default)]
pub(super) struct Tables {
    // The initial join has a fresh slot, distinct from the raw result
    // of a bare resume. Joins containing that slot inherit its additions.
    roots: HashMap<usize, usize>,
    pending: HashMap<usize, Family>,
    linked: HashMap<usize, usize>,
    recursive: HashMap<usize, rows::ReturnedSignature>,
    expanding: Vec<(usize, Node)>,
    cells: HashMap<usize, loops::Cell>,
    loops: BTreeMap<usize, Vec<usize>>,
}

#[derive(Default)]
struct Family {
    // Sources on back edges of a recursive tree parameter. A read
    // before the last edge is closed by the same rule as a loop cell.
    tree_writes: Option<Vec<usize>>,
    aliases: Vec<usize>,
    partials: Vec<usize>,
    calls: Vec<Call>,
    weak: Vec<usize>,
}

pub(in super::super) enum Invocation {
    C,
    Single(Node),
    Pipe(SavedGroup),
    Ready(Rc<Env>, Data),
}

enum Reply {
    Single(Port),
    Structured(Data),
}

struct Call {
    from: usize,
    gate: usize,
    after: usize,
    output: Option<Reply>,
    deferred: bool,
    callee: Data,
    invoke: Invocation,
    env: Env,
    site: Node,
    region: Rc<()>,
    depth: usize,
    delimiter: Option<usize>,
    conditions: Vec<junction::Boundary>,
}

impl Tables {
    pub fn open(&mut self, seed: usize, site: &Node) -> Check<()> {
        if *self.roots.entry(seed).or_insert(seed) != seed {
            return Err(unsupported(site));
        }
        self.pending.entry(seed).or_default();
        Ok(())
    }

    pub fn open_tree(&mut self, root: usize, site: &Node) -> Check<bool> {
        if self.contains(root) {
            return Ok(false);
        }
        self.open(root, site)?;
        self.pending.get_mut(&root).unwrap().tree_writes = Some(Vec::new());
        Ok(true)
    }

    pub fn write_tree(&mut self, root: usize, from: usize) -> bool {
        if let Some(writes) = self
            .pending
            .get_mut(&root)
            .and_then(|f| f.tree_writes.as_mut())
        {
            writes.push(from);
            true
        } else {
            false
        }
    }

    pub fn open_function(
        &mut self,
        seed: usize,
        sig: rows::ReturnedSignature,
        site: &Node,
    ) -> Check<()> {
        self.open(seed, site)?;
        self.recursive.insert(seed, sig);
        Ok(())
    }

    pub fn signature(&self, root: usize, arity: usize) -> Option<rows::ReturnedSignature> {
        self.recursive
            .get(&root)
            .filter(|sig| sig.inputs >= arity)
            .cloned()
    }

    pub fn residual(&mut self, slot: usize, sig: rows::ReturnedSignature) {
        self.recursive.insert(slot, sig);
    }

    pub fn is_empty(&self) -> bool {
        self.roots.is_empty()
    }

    pub fn contains(&self, root: usize) -> bool {
        self.roots.contains_key(&root)
    }

    pub fn linked(&self, root: usize) -> bool {
        self.linked.contains_key(&root)
    }

    pub fn arity(&self, root: usize) -> usize {
        self.linked.get(&root).copied().unwrap_or(1)
    }

    pub fn enter(&mut self, root: usize, site: &Node, recursive: bool) -> Check<bool> {
        if !recursive && !self.linked(root) {
            return Ok(false);
        }
        // A new function may itself call a captured result. Expanding
        // the same call on this path would require a recursive procedure.
        if self.expanding.iter().any(|(i, n)| *i == root && n == site) {
            return Err(unsupported(site));
        }
        self.expanding.push((root, site.clone()));
        Ok(true)
    }

    pub fn leave(&mut self) {
        self.expanding.pop();
    }

    pub fn join(&mut self, input: usize, output: usize, site: &Node) -> Check<()> {
        if let Some(&seed) = self.roots.get(&input) {
            match self.roots.insert(output, seed) {
                None => self.pending.get_mut(&seed).unwrap().aliases.push(output),
                Some(old) if old == seed => (),
                // These two result families finish in different scopes.
                _ => return Err(unsupported(site)),
            }
        }
        Ok(())
    }
}

impl Invocation {
    fn emit(
        &self,
        d: &mut Driver<'_>,
        from: usize,
        env: &Env,
        f: &Data,
        site: &Node,
    ) -> Check<Data> {
        d.dispatch(from, site, |d, target| {
            let value = f.selected_target(target);
            match self {
                Self::C => d.c_call(&mut env.clone(), value, site),
                Self::Single(arg) => d.single_argument(&mut env.clone(), value, arg.clone(), site),
                Self::Pipe(arg) => d.pipe_call(&mut env.clone(), value, arg, site),
                Self::Ready(argument, arg) => d.supply_in(
                    apply::CallScope {
                        body: env,
                        argument,
                    },
                    value,
                    arg.clone(),
                    site,
                ),
            }
        })
    }
}

impl Driver<'_> {
    // Weak positions belong to the static join. Packing this alias as
    // a new closure would create a tag that dispatches back to itself.
    pub(super) fn return_alias(&mut self, mut v: &Data) -> Option<Port> {
        let original = v;
        while let Data::Restricted(_, next) = v {
            v = next;
        }
        let Data::Closure(slot) = v else { return None };
        let root = self.effects.origin(*slot);
        let tables = &mut self.effects.returns;
        let seed = *tables.roots.get(&root)?;
        let keys = &mut tables.pending.get_mut(&seed)?.weak;
        v = original;
        while let Data::Restricted(key, next) = v {
            if !keys.contains(key) {
                keys.push(*key);
            }
            v = next;
        }
        Some(Port::Closure(*slot))
    }

    pub(in super::super) fn invoke_targets(
        &mut self,
        from: usize,
        env: &Env,
        callee: &Data,
        site: &Node,
        invoke: Invocation,
    ) -> Check<Data> {
        let root = self.effects.origin(from);
        let Some(&seed) = self.effects.returns.roots.get(&root) else {
            return invoke.emit(self, from, env, callee, site);
        };
        let gate = self.steps.len();
        self.steps.push(Step::Jump(gate + 1));
        let early = self
            .effects
            .returns
            .recursive
            .get(&root)
            .cloned()
            .filter(|_| self.effects.closures[&root].is_empty());
        let deferred = early.is_some();
        let (output, result) = if let Some(sig) = early {
            // The call occurs in the producer's body. Its targets are
            // determined only after all return expressions are compiled.
            let supplied = if matches!(&invoke, Invocation::C) {
                apply::Arguments::read(site)?.items.len().max(1)
            } else {
                1
            };
            if supplied < sig.inputs {
                let slot = self.opaque(Kind::Closure);
                self.effects.closures.insert(slot, Rc::new([]));
                let tables = &mut self.effects.returns;
                tables.roots.insert(slot, seed);
                let mut remaining = sig;
                remaining.inputs -= supplied;
                tables.recursive.insert(slot, remaining);
                tables.pending.get_mut(&seed).unwrap().partials.push(slot);
                (
                    Some(Reply::Single(Port::Closure(slot))),
                    Data::Closure(slot),
                )
            } else if let Some(slots) = sig.result_slots(self, &[], site)? {
                (Some(Reply::Structured(slots.clone())), slots)
            } else {
                let slot = self.pending(lists::center(&[]));
                (
                    Some(Reply::Single(Port::Pending(slot))),
                    Data::Pending(slot),
                )
            }
        } else {
            let value = invoke.emit(self, from, env, callee, site)?;
            // Both blocks write the same result register. Never read a slot
            // initialized by the unselected block, even for a constant body.
            match value {
                Data::Scalar(..) | Data::Inferred(..) | Data::Sequence(_) | Data::Pending(_) => {
                    let p = self.port(value, site)?;
                    let i = p.slot().ok_or_else(|| mismatch(site))?;
                    let out = self.copy_port(p, Expr::Read(i + 1));
                    self.steps.push(Step::Set {
                        to: out.slot().unwrap(),
                        from: i,
                    });
                    (Some(Reply::Single(out)), out.data(None))
                }
                Data::Tuple(ref items) if items.is_empty() => {
                    (Some(Reply::Single(Port::Unit)), value)
                }
                _ => (None, value),
            }
        };
        let call = Call {
            from,
            gate,
            after: self.steps.len(),
            output,
            deferred,
            invoke,
            callee: callee.clone(),
            env: env.clone(),
            site: site.clone(),
            // Capture the identity even if the first cell will be created later.
            region: self.region.get_or_insert_default().clone(),
            depth: self.depth,
            delimiter: self.effects.active.last().copied(),
            conditions: self
                .conditions
                .iter()
                .map(junction::Boundary::snapshot)
                .collect(),
        };
        self.effects
            .returns
            .pending
            .get_mut(&seed)
            .unwrap()
            .calls
            .push(call);
        Ok(result)
    }

    pub(super) fn link_returns(&mut self, root: usize, complete: Rc<[escape::Alternative]>) {
        // ReturnedArguments.saturated. These ordinary binders
        // introduce no computation between strict arguments. A
        // shorter alternative must run before the next argument.
        let arity = complete
            .iter()
            .map(|arm| bindings::values::returned_width(&arm.body))
            .min()
            .unwrap_or(1)
            .max(1);
        self.effects.closures.insert(root, complete);
        self.effects.returns.linked.insert(root, arity);
    }

    pub(super) fn complete_returns(
        &mut self,
        seed: usize,
        result: usize,
        site: &Node,
    ) -> Check<Vec<usize>> {
        let Some(family) = self.effects.returns.pending.remove(&seed) else {
            return Ok(Vec::new());
        };
        let all = self.effects.closures[&result].clone();
        let mut extra = HashMap::new();
        // All aliases already contain the original seed sites. The
        // least closed set is their union with the final return sites.
        for root in std::iter::once(seed).chain(family.aliases) {
            self.effects.returns.roots.remove(&root);
            if root == result {
                continue;
            }
            let old = self.effects.closures[&root].clone();
            let added: Vec<_> = all
                .iter()
                .filter(|v| old.binary_search_by_key(&v.tag, |x| x.tag).is_err())
                .cloned()
                .collect();
            if added.is_empty() {
                continue;
            }
            let complete = if root == seed {
                all.clone()
            } else {
                let table: BTreeMap<_, _> = old
                    .iter()
                    .chain(&added)
                    .map(|v| (v.tag, v.clone()))
                    .collect();
                table.into_values().collect()
            };
            self.link_returns(root, complete);
            extra.insert(root, added);
        }
        let skip = (!family.calls.is_empty() && self.effects.returns.recursive.contains_key(&seed))
            .then(|| {
                let pc = self.steps.len();
                self.steps.push(Step::Jump(usize::MAX));
                pc
            });
        // Consumers of an earlier partial see its completed table,
        // in the order the calls were encountered in the body.
        for slot in family.partials {
            self.effects.returns.roots.remove(&slot);
        }
        for call in family.calls {
            let root = self.effects.origin(call.from);
            if call.deferred {
                self.additional_returns(None, call, site)?;
            } else if let Some(added) = extra.get(&root) {
                self.additional_returns(Some(added), call, site)?;
            }
        }
        if let Some(skip) = skip {
            self.patch(skip);
        }
        Ok(family.weak)
    }

    fn additional_returns(
        &mut self,
        added: Option<&[escape::Alternative]>,
        c: Call,
        site: &Node,
    ) -> Check<()> {
        // A jump to the new block must stay in the same dynamic scope.
        if self.effects.active.last().copied() != c.delimiter
            || self.conditions.len() > c.conditions.len()
        {
            return Err(unsupported(&c.site));
        }
        let Some(out) = c.output else {
            return Err(unsupported(&c.site));
        };
        let slot = if let Some(added) = added {
            let route = Closing::Route {
                from: c.from,
                tags: added.iter().map(|v| v.tag).collect(),
                target: self.steps.len(),
            };
            self.steps[c.gate] = Step::Handler(Box::new(Control::Closing(route)));
            let slot = self.opaque(Kind::Closure);
            self.effects.closures.insert(slot, Rc::from(added));
            self.steps.push(Step::Set {
                to: slot,
                from: c.from,
            });
            slot
        } else {
            self.patch(c.gate);
            c.from
        };
        let depth = std::mem::replace(&mut self.depth, c.depth);
        let region = self.region.replace(c.region);
        // Preserve condition lookup. A new request to a condition that
        // has already closed must not fall through to an outer test.
        let active = self.conditions.len();
        self.conditions
            .extend(c.conditions.into_iter().skip(active));
        let result = c.invoke.emit(self, slot, &c.env, &c.callee, &c.site);
        self.conditions.truncate(active);
        self.region = region;
        self.depth = depth;
        let result = result?;
        let out = match out {
            Reply::Single(port) => port,
            Reply::Structured(slots) => {
                if !matches!(result, Data::Never(_)) {
                    self.write_packet(&slots, result, &c.site)?;
                }
                self.steps.push(Step::Jump(c.after));
                return Ok(());
            }
        };
        let actual = self.port(result, &c.site)?;
        match (actual, out) {
            (Port::Unit, Port::Unit) | (Port::Never, _) => (),
            (Port::Closure(from), Port::Closure(to)) if c.deferred => {
                let arms = self.effects.closures[&self.effects.origin(from)].clone();
                self.link_returns(to, arms);
                self.steps.push(Step::Set { to, from });
            }
            (
                Port::Scalar(from, _) | Port::Sequence(from) | Port::Pending(from),
                Port::Scalar(to, _) | Port::Sequence(to) | Port::Pending(to),
            ) => {
                self.same_layout(from, to, &c.site)?;
                self.weak.ties.push((from, to));
                self.steps.push(Step::Set { to, from });
            }
            _ => return Err(mismatch(site)),
        }
        self.steps.push(Step::Jump(c.after));
        Ok(())
    }
}
