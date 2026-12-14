//! Fresh.ScriptFreshCallback. Each reinstallation allocates captures,
//! never code. Declare every alternative before compiling even the
//! normal return arm, which can already see the newest callback.
use super::*;
use crate::recursive::branch::handlers::Closing;

mod binding;

pub(super) struct Family {
    recipes: Vec<Recipe>,
    pub(super) grant: Rc<Permission>,
}

struct Recipe {
    node: Node,
    tag: usize,
    bindings: Rc<[(String, Data)]>,
}

impl Driver<'_> {
    pub(super) fn prepare_fresh(
        &mut self,
        local: &mut Env,
        definition: &Node,
        plans: &[rows::FreshCallback],
        site: &Node,
    ) -> Check<()> {
        if plans.is_empty() {
            return Ok(());
        }
        let mut entries = Vec::new();
        // Detach each arm slot from the initial argument's dispatch
        // table. Calls outside this handler cannot see its new lambdas.
        for group in plans.chunk_by(|a, b| a.name == b.name) {
            let name = &group[0].name;
            let Some(value) = local.names.get_mut(name) else {
                continue;
            };
            let Data::Callback(cb) = value else {
                continue;
            };
            let cb = cb.clone();
            let Data::Closure(slot) = cb.callee else {
                return Err(unsupported(site));
            };
            let root = self.effects.origin(slot);
            let mut choices = self.effects.closures[&root].to_vec();
            for alt in &mut choices {
                alt.body = value.selected_target(alt.body.clone());
            }
            self.effects.origins.remove(&slot);
            *value = Data::Closure(slot);
            entries.push((slot, cb, choices, group));
        }
        for (slot, cb, mut choices, group) in entries {
            let mut family = Family {
                recipes: Vec::with_capacity(group.len()),
                grant: cb.boundary(),
            };
            for plan in group {
                let mut env = Env::at(local.position);
                env.inherit(local);
                let mut bindings = Vec::new();
                for (name, shape) in &plan.captures {
                    let value = if matches!(shape, rows::Capture::Parameter) {
                        local.get(name).ok_or_else(|| unsupported(site))?.clone()
                    } else {
                        let value = self.capture_slots(shape);
                        bindings.push((name.clone(), value.clone()));
                        value
                    };
                    env.insert(name.clone(), value);
                }
                let node = definition
                    .token_at_offset(plan.start.into())
                    .right_biased()
                    .and_then(|token| {
                        token.parent_ancestors().find(|n| {
                            n.kind() == K::LambdaExpression
                                && n.text_range().start() == plan.start.into()
                        })
                    })
                    .ok_or_else(|| unsupported(site))?;
                let lambda = Data::Lambda(Rc::new(env), node.clone(), 0);
                let mut body = cb.fresh(local, lambda, &mut self.effects.crossings);
                let layout = Self::capture_layout(&mut body, site)?;
                let tag = self.steps.len();
                self.emit_control(Control::Closing(Closing::Recipe { layout }));
                family.recipes.push(Recipe {
                    node,
                    tag,
                    bindings: bindings.into(),
                });
                choices.push(escape::Alternative {
                    tag,
                    other: Vec::new(),
                    body,
                });
            }
            self.effects.closures.insert(slot, choices.into());
            self.effects.fresh.insert(slot, family);
        }
        Ok(())
    }

    pub(super) fn fresh_argument(
        &mut self,
        to: usize,
        value: Data,
        env: &Env,
        site: &Node,
    ) -> Check<usize> {
        let Data::Callback(cb) = value else {
            return Err(mismatch(site));
        };
        let root = self.effects.origin(to);
        let staged = self.copy_closure(to, site)?;
        match &cb.callee {
            Data::Lambda(closure, node, 0) => {
                let recipe = self.effects.fresh[&root]
                    .recipes
                    .iter()
                    .find(|r| &r.node == node)
                    .ok_or_else(|| unsupported(site))?;
                let tag = recipe.tag;
                // A forwarding helper can have narrowed the permission
                // on the way here. Never silently replace such a path.
                let choices = &self.effects.closures[&root];
                let i = choices
                    .binary_search_by_key(&tag, |v| v.tag)
                    .map_err(|_| unsupported(site))?;
                let Data::Callback(planned) = &choices[i].body else {
                    return Err(unsupported(site));
                };
                if !planned.interchangeable(&cb, env, &self.effects) {
                    return Err(unsupported(site));
                }
                for (name, slots) in recipe.bindings.clone().iter() {
                    let actual = closure.get(name).ok_or_else(|| unsupported(site))?;
                    self.capture_binding(slots, actual, site)?;
                }
                self.emit_control(Control::Closing(Closing::Make { tag, to: staged }));
            }
            Data::Closure(from) if self.effects.origin(*from) == root => {
                self.steps.push(Step::Set {
                    to: staged,
                    from: *from,
                });
            }
            _ => return Err(unsupported(site)),
        }
        Ok(staged)
    }
}
