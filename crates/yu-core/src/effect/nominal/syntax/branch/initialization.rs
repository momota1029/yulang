//! §2. A call returning [] evaluates its argument even though no
//! element needs storage. Keep its initialization dependency when
//! another function captures the result. See Fresh.Initialization.
use super::super::identifier;
use super::{Body, Cause, Diagnostic, K, Name, Node, error, lists::Operand};
use std::collections::HashMap;

pub(super) struct Order {
    current: Context,
    calls: Vec<Vec<usize>>,
    reads: Vec<Option<Read>>,
    roots: Vec<(usize, usize)>,
}

enum Context {
    Function(usize),
    Initializer(usize),
}

struct Read {
    required: usize,
    name: String,
    site: Node,
}

// A consumer's lifted arms share one lexical owner. Resolve all of
// them, including the arms a known tag will skip at run time.
fn function(name: &Name) -> Option<usize> {
    match name {
        Name::Function(i) => Some(*i),
        Name::Consumer(plan) => plan.targets().next(),
        _ => None,
    }
}

impl Order {
    /// Only a known call returning [] can be captured without
    /// accessing another frame. Advertise its type to earlier functions,
    /// keeping the initializer in place. Track lexical shadowing of the
    /// builder, including a later declaration used by a forward call.
    pub(super) fn prepare(
        count: usize,
        names: &mut HashMap<String, Name>,
        lines: &[(Name, String, Body)],
    ) -> Result<Self, Diagnostic> {
        let mut visible: HashMap<&str, &Name> = HashMap::new();
        for (pos, (initial, name, body)) in lines.iter().enumerate() {
            if !visible.contains_key(name.as_str())
                && let Body::Value(rhs, annotation) = body
                && matches!(initial, Name::Later)
            {
                let mut parts = rhs.children();
                if let (Some(id), Some(arg), None) = (parts.next(), parts.next(), parts.next())
                    && id.kind() == K::IdentifierExpression
                    && matches!(arg.kind(), K::MlArgument | K::CallTail)
                {
                    let callee = identifier(&id)?;
                    let target = visible
                        .get(callee.as_str())
                        .copied()
                        .or_else(|| names.get(&callee));
                    if matches!(target, Some(Name::Builder(t)) if t.values.is_empty()) {
                        let mut value = Operand::empty(*annotation, rhs)?;
                        value.required = pos + 1;
                        names.insert(name.clone(), Name::List(value));
                    }
                }
            }
            visible.insert(name, initial);
        }
        Ok(Self::new(count))
    }

    fn new(count: usize) -> Self {
        Self {
            current: Context::Initializer(0),
            calls: vec![vec![]; count],
            reads: (0..count).map(|_| None).collect(),
            roots: Vec::new(),
        }
    }

    pub(super) fn begin(&mut self, name: &Name, ready: usize) {
        self.current = function(name).map_or(Context::Initializer(ready), Context::Function);
    }

    pub(super) fn see(&mut self, name: &Name, id: &str, site: &Node) -> Result<(), Diagnostic> {
        if let Some(j) = function(name) {
            match self.current {
                Context::Function(i) => self.calls[i].push(j),
                Context::Initializer(ready) => self.roots.push((ready, j)),
            }
        } else if let Name::List(list) = name {
            let required = list.required;
            let i = match self.current {
                Context::Function(i) => i,
                Context::Initializer(ready) if required > ready => {
                    return Err(error(site, Cause::BeforeInitialization(id.to_owned())));
                }
                Context::Initializer(_) => return Ok(()),
            };
            let saved = &mut self.reads[i];
            if required > saved.as_ref().map_or(0, |r| r.required) {
                *saved = Some(Read {
                    required,
                    name: id.to_owned(),
                    site: site.clone(),
                });
            }
        }
        Ok(())
    }

    pub(super) fn check(self) -> Result<(), Diagnostic> {
        let mut seen = vec![false; self.calls.len()];
        let mut todo = Vec::new();
        // The number of earlier bindings only increases. Once a function
        // is valid, all later initializers may reuse the same proof.
        for (ready, root) in self.roots {
            todo.push(root);
            while let Some(i) = todo.pop() {
                if std::mem::replace(&mut seen[i], true) {
                    continue;
                }
                if let Some(read) = &self.reads[i]
                    && read.required > ready
                {
                    return Err(error(
                        &read.site,
                        Cause::BeforeInitialization(read.name.clone()),
                    ));
                }
                todo.extend_from_slice(&self.calls[i]);
            }
        }
        Ok(())
    }
}
