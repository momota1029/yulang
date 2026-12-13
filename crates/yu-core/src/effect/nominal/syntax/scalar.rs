//! Resolve a scalar module before passing it to the ordinary SCC
//! resolver and monomorphic compiler. Only function names and first
//! literal bindings can be used before their declaration in this fragment.
use super::{
    Cause, Diagnostic, K, Node, Prelude, children, error, identifier, one, tokens, unsupported,
};
use crate::{
    interval::Term,
    mono::{Value, client::Client, direct::Compiled, predict::Statement},
    recursive::{self, Definition, Definitions, Parameter},
};
use std::{collections::HashMap, sync::Arc};

mod body;
mod expression;

impl Prelude {
    /// Read one module with unary functions, value bindings and a final
    /// expression. Nested calls use Fresh.Mono.Calls.putExpr.
    pub fn compile_scalar(&self, text: Arc<str>) -> Result<Compiled, Diagnostic> {
        let root = self.parse(text)?;
        let mut scope = Scope {
            lib: self,
            names: HashMap::new(),
            constants: HashMap::new(),
        };
        let mut lines = Vec::new();
        let mut items = root.children().peekable();
        let mut functions = Vec::new();
        let mut next_slot = 1;
        while let Some(binding) = items.next_if(|n| n.kind() == K::BindingStatement) {
            let (name, param, rhs) = self.binding(&binding)?;
            if let Some(param) = param {
                let index = functions.len() as u64;
                if !matches!(
                    scope
                        .names
                        .entry(name.clone())
                        .or_insert(Name::Function(index)),
                    Name::Function(_)
                ) {
                    return Err(unsupported(&binding));
                }
                functions.push(index);
                lines.push(Line::Function(index, name, param, rhs));
            } else {
                let slot = next_slot;
                next_slot += 1;
                let rhs = super::expressions::strip(&rhs)?;
                // A prefix operator is an application even when its operand is constant.
                let literal = if rhs
                    .children()
                    .next()
                    .is_some_and(|n| n.kind() == K::PrefixOperatorUse)
                {
                    None
                } else {
                    self.literal(&rhs)?
                };
                let initial = if let Some(value) = literal {
                    scope.constants.insert(slot, value);
                    Name::Value(slot)
                } else {
                    Name::Later
                };
                if matches!(
                    scope.names.entry(name.clone()).or_insert(initial),
                    Name::Function(_)
                ) {
                    return Err(unsupported(&binding));
                }
                lines.push(Line::Value(slot, name, rhs));
            }
        }
        let result = items
            .next()
            .filter(|n| n.kind() == K::OperatorChain)
            .ok_or_else(|| unsupported(&root))?;
        if let Some(extra) = items.next() {
            return Err(unsupported(&extra));
        }
        scope.compile(functions, lines, result)
    }

    pub(super) fn binding(
        &self,
        node: &Node,
    ) -> Result<(String, Option<String>, Node), Diagnostic> {
        self.binding_in(node, &self.exports)
    }

    pub(super) fn binding_in(
        &self,
        node: &Node,
        types: &super::declarations::Scope,
    ) -> Result<(String, Option<String>, Node), Diagnostic> {
        let (name, mut params, body) = self.binding_parts(node, types)?;
        let param = params
            .next()
            .map(|p| types.binding(&p).map(|x| x.unwrap_or_default()))
            .transpose()?;
        if let Some(extra) = params.next() {
            return Err(error(&extra, Cause::Arity));
        }
        Ok((name, param, body))
    }

    pub(super) fn binding_parts(
        &self,
        node: &Node,
        types: &super::declarations::Scope,
    ) -> Result<(String, impl Iterator<Item = Node> + use<>, Node), Diagnostic> {
        let [head, body] = children(node, [K::BindingHeader, K::BindingBody])?;
        let mut header = tokens(&head).map(|t| t.kind());
        if !matches!(header.next(), Some(K::MyKw | K::OurKw | K::PubKw)) || !header.eq([K::Equals])
        {
            return Err(unsupported(&head));
        }
        let pattern = one(&head, K::Pattern)?;
        let mut params = pattern.children();
        let id = params
            .next()
            .filter(|n| n.kind() == K::IdentifierPattern)
            .ok_or_else(|| unsupported(&pattern))?;
        let name = identifier(&id)?;
        if matches!(name.as_str(), "_" | "true" | "false" | "builtin")
            || types.resolve(&id, None)?.is_some()
        {
            return Err(unsupported(&id));
        }
        Ok((name, params, one(&body, K::OperatorChain)?))
    }
}

struct Scope<'a> {
    lib: &'a Prelude,
    names: HashMap<String, Name>,
    constants: HashMap<u64, Value>,
}

#[derive(Clone, Copy)]
enum Name {
    Function(u64),
    Value(u64),
    Later,
}

enum Line {
    Function(u64, String, String, Node),
    Value(u64, String, Node),
}

impl Scope<'_> {
    fn compile(
        mut self,
        names: Vec<u64>,
        lines: Vec<Line>,
        result: Node,
    ) -> Result<Compiled, Diagnostic> {
        let mut declarations = HashMap::with_capacity(names.len());
        let mut locations = Vec::with_capacity(names.len());
        let mut body = Vec::with_capacity(lines.len() - names.len() + 1);
        let mut calls = Vec::new();
        for line in lines {
            match line {
                Line::Function(index, name, param, rhs) => {
                    self.names.insert(name, Name::Function(index));
                    // Result variables are 0..N. Every parameter is fresh.
                    declarations.insert(
                        index,
                        Definition {
                            param: Parameter::Plain(Term::Hole(names.len() as u64 + index)),
                            body: self.body(&param, &rhs)?,
                            extra: vec![],
                        },
                    );
                    locations.push(rhs);
                }
                Line::Value(slot, name, rhs) => {
                    if !self.constants.contains_key(&slot) {
                        self.emit(&mut body, &mut calls, slot, &rhs)?;
                    }
                    self.names.insert(name, Name::Value(slot));
                }
            }
        }
        self.emit(&mut body, &mut calls, 0, &result)?;
        let client = Client {
            captured: self.constants,
            body,
            result: 0,
        };
        let group = Definitions {
            names,
            declarations,
            captured: vec![],
        };
        group.compile(client).map_err(|cause| {
            let site = match cause {
                recursive::Error::InconsistentComponent(i) => {
                    locations.get(i as usize).unwrap_or(&result)
                }
                _ => &result,
            };
            error(site, Cause::Recursive(cause))
        })
    }

    fn resolve(&self, node: &Node, name: String) -> Result<Name, Diagnostic> {
        match self.names.get(&name) {
            Some(Name::Later) => Err(error(node, Cause::BeforeInitialization(name))),
            None => Err(error(node, Cause::Unknown(name))),
            Some(x) => Ok(*x),
        }
    }

    fn target(&self, node: &Node, param: Option<&str>) -> Result<u64, Diagnostic> {
        let name = identifier(node)?;
        if param == Some(&name) {
            return Err(unsupported(node));
        }
        match self.resolve(node, name)? {
            Name::Function(i) => Ok(i),
            _ => Err(unsupported(node)),
        }
    }
}
