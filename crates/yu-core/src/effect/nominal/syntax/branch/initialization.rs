//! §2. Resolve a capture by declaration position before its frame slot
//! is known. Even a call returning [] has an initialization dependency.
//! See Fresh.Initialization and Fresh.Interval.UnionFlow.Capture.
use super::super::identifier;
use super::{Binding, Body, Cause, Diagnostic, K, Name, Node, error, lists::Operand};
use std::collections::HashMap;

pub(super) struct Order {
    current: Context,
    published: Vec<Binding>,
    captured: bool,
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

/// A known call returning [] needs no slots. Advertise its type to
/// earlier functions while keeping its initialization dependency.
pub(super) fn prepare_empty(
    names: &mut HashMap<String, Name>,
    lines: &[(Name, String, Body)],
) -> Result<(), Diagnostic> {
    let mut visible: HashMap<&str, &Name> = HashMap::new();
    for (pos, (initial, name, body)) in lines.iter().enumerate() {
        if !visible.contains_key(name.as_str())
            && let Body::Value(rhs, annotation) = body
            && matches!(initial, Name::Later(_))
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
    Ok(())
}

impl Order {
    pub(super) fn new(count: usize, lines: usize) -> Self {
        Self {
            published: vec![Binding::Missing; lines],
            captured: false,
            current: Context::Initializer(0),
            calls: vec![vec![]; count],
            reads: (0..count).map(|_| None).collect(),
            roots: Vec::new(),
        }
    }

    pub(super) fn capture(&mut self, pos: usize) -> Name {
        self.captured = true;
        Name::Capture(pos)
    }

    pub(super) fn publish(&mut self, pos: usize, name: &Name) {
        self.published[pos] = match name {
            Name::Slot(i, _) => Binding::Value(i - 1),
            Name::List(list) => Binding::List(list.span, list.empty_target),
            _ => unreachable!("only computed bindings are published"),
        };
    }

    pub(super) fn result(&mut self) {
        self.current = Context::Initializer(self.published.len());
    }

    pub(super) fn begin(&mut self, name: &Name, ready: usize) {
        self.current = function(name).map_or(Context::Initializer(ready), Context::Function);
    }

    pub(super) fn see(&mut self, name: &Name, id: &str, site: &Node) -> Result<(), Diagnostic> {
        // The final expression runs after all values are available.
        // Its lifted arms can still use capture() for slot resolution.
        if matches!(self.current, Context::Initializer(t) if t == self.published.len()) {
            return Ok(());
        }
        if let Some(j) = function(name) {
            match self.current {
                Context::Function(i) => self.calls[i].push(j),
                Context::Initializer(ready) => self.roots.push((ready, j)),
            }
        } else {
            let required = match name {
                Name::List(list) => list.required,
                Name::Later(pos) | Name::Slot(_, pos) => *pos + 1,
                _ => return Ok(()),
            };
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

    pub(super) fn check(self) -> Result<Vec<Binding>, Diagnostic> {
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
        Ok(if self.captured {
            self.published
        } else {
            Vec::new()
        })
    }
}
