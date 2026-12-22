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
    bindings: Rc<[CaptureSlot]>,
}

struct CaptureSlot {
    name: String,
    value: Data,
    scalar_only: bool,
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
                        bindings.push(CaptureSlot {
                            name: name.clone(),
                            value: value.clone(),
                            scalar_only: matches!(shape, rows::Capture::Scalar),
                        });
                        value
                    };
                    env.insert(name.clone(), value);
                }
                let kind = if plan.local_binding.is_some() {
                    K::BindingStatement
                } else {
                    K::LambdaExpression
                };
                let node = definition
                    .token_at_offset(plan.start.into())
                    .right_biased()
                    .and_then(|token| {
                        token.parent_ancestors().find(|n| {
                            n.kind() == kind && n.text_range().start() == plan.start.into()
                        })
                    })
                    .ok_or_else(|| unsupported(site))?;
                let (node, value) = if let Some(name) = &plan.local_binding {
                    let group = if let Some(group) = self.decisions.local_groups.get(&node) {
                        group.clone()
                    } else {
                        bindings::Group::read(self, env.position, &node)?
                    };
                    group.install(&mut env);
                    let Some(value @ Data::Partial(part)) = env.get(name) else {
                        return Err(unsupported(site));
                    };
                    let (body, _) = part.local_callback().ok_or_else(|| unsupported(site))?;
                    (body.clone(), value.clone())
                } else {
                    (node.clone(), Data::Lambda(Rc::new(env), node, 0))
                };
                let mut body = cb.fresh(local, value, &mut self.effects.crossings);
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

    pub(super) fn install_fresh(&mut self, slot: usize, owner: usize) {
        for recipe in &self.effects.fresh[&slot].recipes {
            self.effects
                .installations
                .insert(recipe.tag, (owner, Rc::new(Permission::Glob)));
        }
    }

    pub(super) fn fresh_argument(
        &mut self,
        to: usize,
        value: Data,
        env: &Env,
        recursive: bool,
        site: &Node,
    ) -> Check<usize> {
        let Data::Callback(cb) = value else {
            return Err(mismatch(site));
        };
        let root = self.effects.origin(to);
        let staged = self.copy_closure(to, site)?;
        match &cb.callee {
            Data::Closure(from) if self.effects.origin(*from) == root => {
                self.steps.push(Step::Set {
                    to: staged,
                    from: *from,
                });
            }
            callee => {
                let (node, closure) = fresh_source(callee).ok_or_else(|| unsupported(site))?;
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
                let mut expected = planned.clone();
                if recursive {
                    Rc::make_mut(&mut expected).at_call(env);
                }
                if !expected.interchangeable(&cb, env, &self.effects) {
                    return Err(unsupported(site));
                }
                for slot in recipe.bindings.clone().iter() {
                    let actual = closure.get(&slot.name).ok_or_else(|| unsupported(site))?;
                    if slot.scalar_only && !matches!(actual, Data::Scalar(..) | Data::Inferred(..))
                    {
                        return Err(unsupported(site));
                    }
                    self.capture_binding(&slot.value, actual, site)?;
                }
                self.emit_control(Control::Closing(Closing::Make { tag, to: staged }));
            }
        }
        Ok(staged)
    }
}

/// The AST identity identifies the code; the environment is the snapshot
/// from the actual value. A named declaration is not resolved again at a call.
pub(super) fn fresh_source(value: &Data) -> Option<(&Node, &Env)> {
    match value {
        Data::Lambda(env, node, 0) => Some((node, env)),
        Data::Partial(part) => part.local_callback(),
        _ => None,
    }
}
