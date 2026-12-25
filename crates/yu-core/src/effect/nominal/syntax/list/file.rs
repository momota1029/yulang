//! §4.7. Keep the distinction between a value and an application in
//! the syntax, before either is lowered to an empty list.
use super::super::children;
use super::{
    Cause, Diagnostic, K, Node, Prelude, error, identifier, one, span, strip, tokens, unsupported,
};
use crate::interval::list::program::{Atom, Image, Job, Library, Template, assemble};
use std::{collections::HashMap, ops::Range, sync::Arc};

impl Prelude {
    /// Resolve unary list functions, literals, aliases and annotations.
    /// Cast paths are selected in the supplied library before emission.
    pub fn compile_lists(&self, text: Arc<str>, lib: &Library) -> Result<Image, Diagnostic> {
        let root = self.parse(text)?;
        let mut items = root.children().peekable();
        let mut scope = Scope::default();
        let mut lines = Vec::new();
        while let Some(n) = items.next_if(|n| n.kind() == K::BindingStatement) {
            let (name, mut params, body) = self.binding_parts(&n, &self.exports)?;
            let first = params.next();
            if let Some(extra) = params.next() {
                return Err(unsupported(&extra));
            }
            let mut annotation = None;
            let rhs = match first {
                Some(a) if a.kind() == K::PatternTypeAnnotation => {
                    annotation = Some((target(&a, lib)?, a));
                    self.list_rhs(&body)?
                }
                Some(p) => {
                    let arg = self.exports.binding(&p)?.unwrap_or_default();
                    Rhs::Function(self.list_template(&body, &arg)?)
                }
                None => self.list_rhs(&body)?,
            };
            let initial = match &rhs {
                Rhs::Function(f) => Name::Function(f.clone()),
                Rhs::Literal(t, site) if t.values.is_empty() && annotation.is_none() => {
                    Name::Poly(t.clone(), site.clone())
                }
                _ => Name::Later,
            };
            scope.names.entry(name.clone()).or_insert(initial);
            lines.push((name, rhs, annotation));
        }
        let result = items
            .next()
            .filter(|n| n.kind() == K::OperatorChain)
            .ok_or_else(|| unsupported(&root))?;
        if let Some(extra) = items.next() {
            return Err(unsupported(&extra));
        }
        for (name, rhs, annotation) in lines {
            let mut value = scope.resolve(rhs)?;
            if let Some((ty, site)) = annotation {
                let (index, _) = scope.instantiate(value);
                let target = &mut scope.jobs[index].target;
                if target.as_ref().is_some_and(|prev| *prev != ty) {
                    return Err(error(&site, Cause::InconsistentTypes));
                }
                *target = Some(ty);
                value = Name::Shared(index);
            }
            scope.names.insert(name, value);
        }
        let value = scope.resolve(self.list_rhs(&result)?)?;
        let (index, generalized) = scope.instantiate(value);
        assemble(scope.jobs, index, generalized, lib).map_err(|range| Diagnostic {
            range,
            cause: Cause::InconsistentTypes,
            constructor: None,
            operation: None,
            shape: None,
            origins: None,
            source: None,
        })
    }

    fn list_rhs(&self, body: &Node) -> Result<Rhs, Diagnostic> {
        let expr = strip(body)?;
        if let Ok(list) = one(&expr, K::ListExpression) {
            return Ok(Rhs::Literal(
                self.elements(&expr, None)?.template()?,
                span(&list),
            ));
        }
        if let Ok(id) = one(&expr, K::IdentifierExpression) {
            return Ok(Rhs::Ref(identifier(&id)?, id));
        }
        let [id, arg] = children(&expr, [K::IdentifierExpression, K::MlArgument])?;
        let input = strip(&one(&arg, K::OperatorChain)?)?;
        let value = self
            .operand(&input, None)?
            .resolve()?
            .ok_or_else(|| unsupported(&arg))?;
        Ok(Rhs::Call(identifier(&id)?, id, span(&expr), value))
    }
}

fn target(annotation: &Node, lib: &Library) -> Result<String, Diagnostic> {
    let ty = one(annotation, K::TypeExpression)?;
    if !tokens(&ty).map(|t| t.kind()).eq([K::Identifier]) || identifier(&ty)? != "list" {
        return Err(unsupported(&ty));
    }
    let arg = one(&one(&ty, K::TypeApplyArgument)?, K::TypeExpression)?;
    if arg.children().next().is_some() || !tokens(&arg).map(|t| t.kind()).eq([K::Identifier]) {
        return Err(unsupported(&arg));
    }
    let name = identifier(&arg)?;
    if !lib.known(&name) {
        return Err(error(&arg, Cause::Unknown(name)));
    }
    Ok(match crate::interval::Base::from_name(&name) {
        Some(k) => k.name().to_owned(),
        None => name,
    })
}

enum Rhs {
    Literal(Arc<Template>, Range<usize>),
    Function(Arc<Template>),
    Ref(String, Node),
    Call(String, Node, Range<usize>, Arc<Atom>),
}

#[derive(Default)]
struct Scope {
    names: HashMap<String, Name>,
    jobs: Vec<Job>,
}

#[derive(Clone)]
enum Name {
    Later,
    Function(Arc<Template>),
    Poly(Arc<Template>, Range<usize>),
    Shared(usize),
}

impl Scope {
    fn lookup(&self, name: String, id: &Node) -> Result<Name, Diagnostic> {
        match self.names.get(&name) {
            None => Err(error(id, Cause::Unknown(name))),
            Some(Name::Later) => Err(error(id, Cause::BeforeInitialization(name))),
            Some(value) => Ok(value.clone()),
        }
    }

    fn resolve(&mut self, rhs: Rhs) -> Result<Name, Diagnostic> {
        Ok(match rhs {
            Rhs::Function(f) => Name::Function(f),
            Rhs::Literal(t, site) if t.values.is_empty() => Name::Poly(t, site),
            Rhs::Literal(t, site) => Name::Shared(self.allocate(t, site, None)),
            Rhs::Ref(name, id) => match self.lookup(name, &id)? {
                Name::Function(_) => return Err(error(&id, Cause::Arity)),
                value => value,
            },
            Rhs::Call(name, id, site, value) => {
                let Name::Function(t) = self.lookup(name, &id)? else {
                    return Err(error(&id, Cause::Arity));
                };
                Name::Shared(self.allocate(t, site, Some(value)))
            }
        })
    }

    fn instantiate(&mut self, name: Name) -> (usize, bool) {
        match name {
            Name::Shared(i) => (i, false),
            Name::Poly(t, site) => (self.allocate(t, site, None), true),
            Name::Later | Name::Function(_) => unreachable!("resolved list expression"),
        }
    }

    fn allocate(
        &mut self,
        template: Arc<Template>,
        site: Range<usize>,
        input: Option<Arc<Atom>>,
    ) -> usize {
        let index = self.jobs.len();
        self.jobs.push(Job {
            site,
            template,
            input,
            target: None,
        });
        index
    }
}
