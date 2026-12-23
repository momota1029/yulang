//! §4.6, §5. Check concrete operations on a stored callback.
use super::*;

impl Driver<'_> {
    // §4.6. The constructor checked in the enclosing SCC may take a
    // parameter. When a use has no exportable scheme, its argument can
    // still carry a concrete operation. Reopen only the stored stages.
    pub(in super::super::super) fn conflicting_field_row(
        &self,
        value: &Data,
        result: &Node,
        shape: &attached::Shape,
        site: &Node,
    ) -> bool {
        let mut targets = Vec::new();
        let mut tail = result.clone();
        loop {
            let bound = if let Some(row) = annotation(&tail) {
                let Ok(fields) = self.effects.catalog.field_row(&row, shape) else {
                    return false;
                };
                // An owner parameter can absorb a residual. A locally
                // quantified row has to admit the empty instantiation.
                fields.tail.is_none().then(|| {
                    fields
                        .named
                        .into_iter()
                        .flat_map(|(_, parent, _)| self.effects.catalog.keys(parent))
                        .collect()
                })
            } else {
                Some(Vec::new())
            };
            targets.push(bound);
            let Some(next) = tail.last_child().filter(|n| n.kind() == K::TypeArrowTail) else {
                break;
            };
            let Ok(next) = one(&next, K::TypeExpression) else {
                return false;
            };
            tail = next;
        }
        if targets.iter().all(Option::is_none) {
            return false;
        }
        let examine = || {
            self.probe(&Env::default(), |s, _| {
                let mut id = s.stored_closure(value, site)?;
                let required = s.g.row();
                for bound in targets {
                    let stage = s.g.callable(id);
                    if let Some(keys) = bound {
                        if keys.is_empty() {
                            s.g.include(stage.latent, required);
                        } else {
                            s.g.residual(stage.latent, keys, required);
                        }
                    }
                    id = stage.output;
                }
                Some(required)
            })
        };
        let evidence = match self.link {
            Some(link) => link.without_test_reads(examine),
            None => examine(),
        };
        evidence.is_some_and(|(g, row)| !g.visible(row).is_empty())
    }
}

fn callee(mut v: &Data) -> &Data {
    loop {
        match v {
            Data::Callback(c) => v = &c.callee,
            Data::Restricted(_, x) => v = x,
            _ => return v,
        }
    }
}

// A value supplied to an earlier stage can itself be invoked at a
// later stage. Connect it to its input without including the earlier
// latent row. Only direct binders identify the whole argument.
fn supplied_names(value: &Data) -> Vec<Option<String>> {
    let direct = |p: &Param| {
        let Param::Pattern {
            node,
            computation: false,
            ..
        } = p
        else {
            return None;
        };
        let head = node
            .first_child()
            .filter(|n| n.kind() == K::IdentifierPattern)?;
        identifier(&head).ok()
    };
    match value {
        Data::Partial(p) => {
            let f = p.target();
            f.receiver
                .iter()
                .map(|r| Some(r.name.clone()))
                .chain(f.params.iter().take(p.next).map(direct))
                .collect()
        }
        Data::Lambda(_, n, applied) => lambda::parameters(n)
            .take(*applied)
            .map(|p| match p {
                lambda::Parameter::Name(t) => Some(t.text().to_owned()),
                lambda::Parameter::Pattern(pat) => direct(&Param::read(pat)),
            })
            .collect(),
        _ => Vec::new(),
    }
}

fn closure(v: &Data) -> Option<&Data> {
    let f = callee(v);
    matches!(
        f,
        Data::Function(_) | Data::Partial(_) | Data::Lambda(..) | Data::Closure(_)
    )
    .then_some(f)
}

impl Source<'_, '_> {
    // The edges of the captured environment are lexical, not arguments
    // to be run. Use a worklist so composition does not grow the stack.
    fn stored_closure(&mut self, value: &Data, site: &Node) -> Option<Id> {
        self.g.linked_cells = Some(Box::default());
        let root = self.g.port();
        let mut pending = vec![(callee(value), root)];
        let mut left = TREE_LIMIT;
        let mut slots = HashMap::new();
        let effects = &self.d.effects;
        while let Some((value, target)) = pending.pop() {
            left = left.checked_sub(1)?;
            let (env, names) = match value {
                Data::Closure(slot) => {
                    let id = if let Some(&id) = slots.get(slot) {
                        id
                    } else {
                        let id = self.g.port();
                        slots.insert(*slot, id);
                        for alt in effects.closure_bodies(*slot)? {
                            pending.push((callee(alt), id));
                        }
                        id
                    };
                    self.g.flow(id, target);
                    continue;
                }
                Data::Function(f) => {
                    self.position = f.position;
                    let id = self.field_definition(f)?;
                    self.g.flow(id, target);
                    continue;
                }
                Data::Partial(p) => (
                    &p.local,
                    std::borrow::Cow::Borrowed(p.target().references.as_slice()),
                ),
                Data::Lambda(env, n, _) => (
                    env.as_ref(),
                    std::borrow::Cow::Owned(bindings::free_references(n)),
                ),
                _ => return None,
            };
            self.position = env.position;
            let mut params = HashMap::new();
            for name in names.iter().filter(|t| bindings::local_name(t)) {
                let alias = name.text().strip_prefix('&').map(|x| format!("${x}"));
                let key = alias.as_deref().unwrap_or(name.text());
                if params.contains_key(key) {
                    continue;
                }
                let Some(v) = env.get(key) else { continue };
                let port = match callee(v) {
                    Data::Cell(_) => self.captured_cell(v, key, site)?,
                    Data::Record(Some(name), _)
                        if let Some(layout) = self.d.attached.layouts.get(name)
                            && layout.arity == 0 =>
                    {
                        products::nominal(self.d, self.g, layout.id, true)?
                    }
                    f if let Some(f) = closure(f) => {
                        let leaf = self.g.port();
                        pending.push((f, leaf));
                        leaf
                    }
                    x => self.g.constant(x).unwrap_or_else(|| self.g.port()),
                };
                params.insert(key.to_owned(), port);
            }
            let mut s = self.scoped(&params);
            let mut id = match value {
                Data::Partial(p) => s.field_definition(p.target())?,
                Data::Lambda(_, n, _) => {
                    let now = s.g.row();
                    s.expr(n, now)?
                }
                _ => return None,
            };
            let names = supplied_names(value);
            for (i, key) in names.iter().enumerate() {
                let stage = s.g.callable(id);
                if !names[i + 1..].contains(key)
                    && let Some(f) = key.as_ref().and_then(|k| env.get(k)).and_then(closure)
                {
                    pending.push((f, stage.input));
                }
                id = stage.output;
            }
            s.g.flow(id, target);
        }
        Some(root)
    }
}
