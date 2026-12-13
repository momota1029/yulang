//! Resolve first-order source into the shared interval and stack compiler.
//! The closed entry is function zero, with an unused argument.
use super::{Cause, Diagnostic, K, Node, Prelude, error, expressions::strip, one, unsupported};
use crate::{
    mono,
    recursive::branch::{Expr, Function, Program, Value},
};
use std::{collections::HashMap, sync::Arc};

mod expression;
mod methods;

impl Prelude {
    /// Infer all declarations, including unused functions. The last
    /// expression runs after the ordered computed bindings.
    pub fn compile_program(&self, text: Arc<str>) -> Result<Program, Diagnostic> {
        self.compile_program_with_fuel(text, 65_536)
    }

    /// The per-action VM step budget is independent of call depth.
    pub fn compile_program_with_fuel(
        &self,
        text: Arc<str>,
        fuel: usize,
    ) -> Result<Program, Diagnostic> {
        let root = self.parse(text)?;
        let mut names = HashMap::new();
        let mut lines = Vec::new();
        let mut items = root.children().peekable();
        let methods = methods::Methods::collect(std::iter::from_fn(|| {
            items.next_if(|n| n.kind() == K::ActDeclaration)
        }))?;
        let mut next = 1;
        while let Some(binding) = items.next_if(|n| n.kind() == K::BindingStatement) {
            let (name, param, rhs) = self.binding(&binding)?;
            let rhs = strip(&rhs)?;
            let initial = if param.is_some() {
                next += 1;
                Name::Function(next - 1)
            } else {
                self.forward(&rhs)?.map_or(Name::Later, Name::Literal)
            };
            names.entry(name.clone()).or_insert_with(|| initial.clone());
            lines.push((initial, name, param, rhs));
        }
        let result = items
            .next()
            .filter(|n| n.kind() == K::OperatorChain)
            .ok_or_else(|| unsupported(&root))?;
        if let Some(extra) = items.next() {
            return Err(unsupported(&extra));
        }

        let mut functions = Vec::with_capacity(next);
        let mut bindings = Vec::new();
        let mut sites = vec![result.clone()];
        let mut scope = Scope {
            lib: self,
            methods,
            fuel,
            names,
            param: None,
        };
        for (initial, name, param, rhs) in lines {
            if let Some(param) = param {
                scope.names.insert(name, initial);
                scope.param = Some(param);
                functions.push(Function {
                    bindings: vec![],
                    body: scope.expr(&rhs)?,
                });
                scope.param = None;
                sites.push(rhs);
            } else if let Name::Literal(_) = initial {
                scope.names.insert(name, initial);
            } else {
                bindings.push(scope.expr(&rhs)?);
                scope.names.insert(name, Name::Slot(bindings.len()));
            }
        }
        functions.insert(
            0,
            Function {
                bindings,
                body: scope.expr(&result)?,
            },
        );
        Program::compile(functions).map_err(|d| error(&sites[d.function], Cause::Branch(d.error)))
    }

    fn forward(&self, rhs: &Node) -> Result<Option<Value>, Diagnostic> {
        if rhs
            .children()
            .next()
            .is_some_and(|x| x.kind() == K::PrefixOperatorUse)
        {
            return Ok(None);
        }
        if let Ok(node) = one(rhs, K::StringLiteral) {
            if node.children().any(|x| x.kind() == K::StringInterpolation) {
                return Ok(None);
            }
            let parts = super::message::parts::<Node>(&node, Err).map_err(|n| unsupported(&n))?;
            let mut text = String::new();
            for part in parts {
                if let super::message::Part::Text(s) = part {
                    text.push_str(&s);
                }
            }
            return Ok(Some(Value::Text(text.into())));
        }
        Ok(self.literal(rhs)?.map(convert))
    }
}

fn convert(v: mono::Value) -> Value {
    match v {
        mono::Value::Bit(b) => Value::Bit(b),
        mono::Value::Num(x) => Value::Num(x),
    }
}

#[derive(Clone)]
enum Name {
    Function(usize),
    Literal(Value),
    Slot(usize),
    Later,
}

struct Scope<'a> {
    lib: &'a Prelude,
    methods: methods::Methods,
    fuel: usize,
    names: HashMap<String, Name>,
    param: Option<String>,
}

impl Scope<'_> {
    fn resolve(&self, n: &Node) -> Result<Name, Diagnostic> {
        let id = super::identifier(n)?;
        if self.param.as_ref() == Some(&id) {
            return Ok(Name::Slot(0));
        }
        match self.names.get(&id) {
            Some(Name::Later) => Err(error(n, Cause::BeforeInitialization(id))),
            Some(Name::Slot(_)) if self.param.is_some() => Err(unsupported(n)),
            Some(x) => Ok(x.clone()),
            None => Err(error(n, Cause::Unknown(id))),
        }
    }
}
