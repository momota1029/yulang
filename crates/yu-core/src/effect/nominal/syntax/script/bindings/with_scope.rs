//! §3.5. Schedule the declarations once. Initializers see the whole
//! group, while the target sees only the exported names.
use super::*;
use crate::recursive::graph::partition;

pub(in super::super) struct Plan {
    pub steps: Vec<Step>,
    private: Vec<String>,
}

pub(in super::super) enum Step {
    Value(Node),
    Functions(Group),
}

impl Plan {
    // Project the initializer schedule back to source. A mutually
    // recursive local group needs joint closure conversion.
    pub(in super::super) fn source_order(&self, tail: &Node) -> Option<Vec<Node>> {
        let mut functions = HashMap::new();
        for entry in entries(tail).ok()? {
            let (node, name, _) = entry.ok()?;
            functions.insert(name, node);
        }
        self.steps
            .iter()
            .map(|step| match step {
                Step::Value(node) => Some(node.clone()),
                Step::Functions(group) => {
                    let [(name, _)] = group.functions.as_slice() else {
                        return None;
                    };
                    functions.remove(name)
                }
            })
            .collect()
    }

    pub(in super::super) fn restore_locals(&self, outer: &Env, inner: &mut Env) {
        for key in &self.private {
            if let Some(value) = outer.names.get(key) {
                inner.names.insert(key.as_str().into(), value.clone());
            } else {
                inner.names.remove(key);
            }
        }
    }

    pub(in super::super) fn restore<T: Clone>(
        &self,
        outer: &HashMap<String, T>,
        inner: &mut HashMap<String, T>,
    ) {
        for key in &self.private {
            if let Some(value) = outer.get(key) {
                inner.insert(key.clone(), value.clone());
            } else {
                inner.remove(key);
            }
        }
    }
}

impl Driver<'_> {
    pub(in super::super) fn with_plan(
        &self,
        position: Option<usize>,
        tail: &Node,
        is_bound: &dyn Fn(&str) -> bool,
    ) -> Check<Rc<Plan>> {
        if let Some(plan) = self.with_plans.borrow().get(tail) {
            return Ok(plan.clone());
        }
        let plan = Rc::new(build(self, position, tail, is_bound)?);
        self.with_plans
            .borrow_mut()
            .insert(tail.clone(), plan.clone());
        Ok(plan)
    }
}

struct Member {
    name: String,
    item: Node,
    function: Option<Data>,
    strict: bool,
}

pub(super) fn entries(tail: &Node) -> Check<impl Iterator<Item = Check<(Node, String, bool)>>> {
    let block = one(tail, K::IndentedStatementBlock)?;
    Ok(block
        .children()
        .filter(|stmt| stmt.kind() != K::BlockStatementSeparator)
        .map(|stmt| {
            let item = one(&stmt, K::BindingStatement)?;
            let head = item.first_child().ok_or_else(|| unsupported(&item))?;
            let exported = tokens(&head).any(|t| matches!(t.kind(), K::OurKw | K::PubKw));
            let pat = one(&head, K::Pattern)?;
            let id = pat
                .first_child()
                .filter(|id| id.kind() == K::IdentifierPattern)
                .ok_or_else(|| unsupported(&pat))?;
            Ok((item, identifier(&id)?, exported))
        }))
}

fn build(
    d: &Driver<'_>,
    position: Option<usize>,
    tail: &Node,
    is_bound: &dyn Fn(&str) -> bool,
) -> Check<Plan> {
    let mut names = HashMap::new();
    let mut private = Vec::new();
    let entries = entries(tail)?.collect::<Check<Vec<_>>>()?;
    for (i, (item, name, exported)) in entries.iter().enumerate() {
        if name != "_" && names.insert(name.clone(), i).is_some() {
            return Err(error(item, Cause::Duplicate(name.clone())));
        }
        if !exported && name != "_" {
            private.push(name.clone());
        }
    }
    let mut members = Vec::with_capacity(entries.len());
    for (item, name, _) in entries {
        let (_, rhs) = d.declaration(position, BindingSyntax::read(&item)?, None)?;
        let (function, strict) = match rhs {
            Rhs::Function(f) => (Some(f), false),
            Rhs::Initializer { body, .. } => {
                // An outer name can denote a computation argument.
                let values = values::Values {
                    driver: d,
                    position,
                    is_bound: &|key| names.contains_key(key) || is_bound(key),
                    named: &|_, _| None,
                };
                (None, !values.is_value(&body))
            }
        };
        members.push(Member {
            name,
            item,
            function,
            strict,
        });
    }

    let mut edges = vec![Vec::new(); members.len()];
    let mut previous = None;
    for (i, m) in members.iter().enumerate() {
        if let Some(f) = &m.function {
            let def = f.row_definition().ok_or_else(|| unsupported(&m.item))?;
            edges[i].extend(
                def.lexical_names()
                    .filter_map(|name| names.get(name).copied()),
            );
        } else {
            let body = m.item.last_child().ok_or_else(|| unsupported(&m.item))?;
            edges[i].extend(
                free_references(d.link, &body)
                    .iter()
                    .filter(|t| local_name(t))
                    .filter_map(|t| names.get(t.text()).copied()),
            );
        }
        if m.strict {
            edges[i].extend(previous.replace(i));
        }
    }

    let mut steps = Vec::new();
    for ids in partition(&edges, std::iter::empty()).members {
        let recursive = ids.len() > 1 || edges[ids[0]].contains(&ids[0]);
        if let Some(m) = ids
            .iter()
            .map(|&i| &members[i])
            .find(|m| m.function.is_none())
        {
            if recursive {
                return Err(error(&m.item, Cause::BeforeInitialization(m.name.clone())));
            }
            steps.push(Step::Value(m.item.clone()));
        } else {
            let functions = ids
                .iter()
                .map(|&i| {
                    let m = &mut members[i];
                    let value = m.function.take().unwrap();
                    if recursive {
                        value.row_definition().unwrap().recursive.set(true);
                    }
                    (m.name.clone(), value)
                })
                .collect();
            steps.push(Step::Functions(Group {
                functions,
                components: vec![(0..ids.len()).collect()],
                after: None,
            }));
        }
    }
    Ok(Plan { steps, private })
}
