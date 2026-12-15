//! Reuse the library definition of each terminal output call. Specialize
//! it once on a symbolic scalar input, then relocate its straight-line
//! slots at every use. Only out::write is a host operation.
use super::super::{declarations, expressions::strip};
use super::*;

#[derive(Default)]
pub(in super::super) struct Console<'a> {
    driver: Option<Driver<'a>>,
    templates: HashMap<String, Vec<Expr>>,
}

pub(in super::super) enum Observation {
    Root(usize),
    Write(usize),
}

impl Observation {
    pub(super) fn index(&self) -> usize {
        match *self {
            Self::Root(i) | Self::Write(i) => i,
        }
    }
}

impl<'a> Console<'a> {
    pub fn output(
        &mut self,
        lib: &'a Prelude,
        types: &declarations::Scope,
        expr: &Node,
        bound: impl FnOnce(&str) -> bool,
    ) -> Check<Option<(Node, &[Expr])>> {
        let mut nodes = expr.children();
        let (Some(head), Some(tail), None) = (nodes.next(), nodes.next(), nodes.next()) else {
            return Ok(None);
        };
        if head.kind() != K::IdentifierExpression
            || !matches!(
                tail.kind(),
                K::MlArgument | K::CallTail | K::ColonApplicationTail
            )
        {
            return Ok(None);
        }
        let name = identifier(&head)?;
        if bound(&name) || types.resolve(&head, None)?.is_some() {
            return Ok(None);
        }
        if self.driver.is_none() {
            self.driver = Some(lib.driver()?);
        }
        let d = self.driver.as_mut().unwrap();
        let Some(f) = d.globals.get(&name).cloned() else {
            return Ok(None);
        };
        let arg = single(&tail)?;
        if arg.kind() != K::OperatorChain {
            return Err(unsupported(&arg));
        }
        let template = match self.templates.entry(name) {
            std::collections::hash_map::Entry::Occupied(x) => x.into_mut(),
            std::collections::hash_map::Entry::Vacant(x) => {
                let value = d.supply(
                    &Env::default(),
                    f,
                    Data::Inferred(Expr::Read(0), None),
                    &head,
                )?;
                if !matches!(value,Data::Tuple(t) if t.is_empty())
                    || !matches!(d.publish.last(), Some(Event::Write))
                    || !d
                        .publish
                        .iter()
                        .rev()
                        .skip(1)
                        .all(|e| matches!(e, Event::Private))
                    || d.steps
                        .iter()
                        .enumerate()
                        .any(|(i, s)| !matches!(s,Step::Eval(j) if *j==i))
                {
                    return Err(unsupported(&head));
                }
                d.publish.clear();
                d.steps.clear();
                x.insert(std::mem::take(&mut d.cells))
            }
        };
        Ok(Some((strip(&arg)?, template)))
    }
}

// An output adapter can read its argument and earlier private slots.
// Reject any new library constructs not covered by that invariant.
pub(in super::super) fn relocate<A>(expr: &Expr, base: usize, site: &Node) -> Check<Expr<A>> {
    let child = |x: &Expr| relocate(x, base, site).map(Box::new);
    Ok(match expr {
        Expr::Read(i) => Expr::Read(base + i),
        Expr::Literal(v) => Expr::Literal(v.clone()),
        Expr::Ascribe(u, x) => Expr::Ascribe(*u, child(x)?),
        Expr::Display(x) => Expr::Display(child(x)?),
        Expr::Format(spec, x) => Expr::Format(spec.clone(), child(x)?),
        Expr::Binary(op, x, y) => Expr::Binary(*op, child(x)?, child(y)?),
        _ => return Err(unsupported(site)),
    })
}

impl Prelude {
    pub(super) fn driver(&self) -> Check<Driver<'_>> {
        let mut d = Driver {
            lib: self,
            #[cfg(test)]
            prerequisite_reports: Vec::new(),
            #[cfg(test)]
            dictionary_calls: Vec::new(),
            #[cfg(test)]
            method_reports: Vec::new(),
            types: super::super::declarations::Scope::child(self.exports.clone()),
            library: Default::default(),
            link: None,
            cells: Vec::new(),
            publish: Vec::new(),
            globals: Env::default(),
            call_plans: Default::default(),
            buffered_plans: Default::default(),
            method_plans: Default::default(),
            display_plans: Default::default(),
            keyed_plans: Default::default(),
            shapes: HashMap::new(),
            attached: attached::Catalog::default(),
            methods: HashMap::new(),
            bundled: Default::default(),
            casts: HashMap::new(),
            depth: 0,
            region: Rc::new(()),
            next_cell: 0,
            weak: Default::default(),
            stored: Default::default(),
            effects: Default::default(),
            layouts: Default::default(),
            list_writers: Default::default(),
            list_links: Vec::new(),
            junction: None,
            loops: None,
            conditions: Vec::new(),
            labels: Vec::new(),
            steps: Vec::new(),
        };
        let console = self.bundled(super::super::prelude::Module::Console)?;
        d.effects
            .catalog
            .console(&console, &d.types, self.exports.acts.len())?;
        for item in console.children().skip(1) {
            d.declare(&item)?;
        }
        let fmt = self.bundled(super::super::prelude::Module::Format)?;
        let display = one(&fmt, K::RoleDeclaration)?;
        let body = display.last_child().ok_or_else(|| unsupported(&display))?;
        for stmt in body.children().filter(|n| n.kind() == K::Statement) {
            let item = one(&stmt, K::BindingStatement)?;
            if item.children().any(|n| n.kind() == K::BindingBody) {
                d.method(&item, "")?;
            }
        }
        // Only bundled definitions exist at this point. Reuse their
        // immutable schemes in source order, never the per-image nodes.
        let mut definitions: Vec<_> = d
            .globals
            .names
            .values()
            .filter_map(Data::row_definition)
            .chain(d.methods.values())
            .cloned()
            .collect();
        definitions.sort_unstable_by_key(|f| (f.receiver.is_some(), f.body.text_range().start()));
        let cache = self.console_schemes();
        if let Some(schemes) = cache.get() {
            for (f, scheme) in definitions.iter().zip(schemes) {
                let _ = f.inferred.set(scheme.clone());
            }
        } else {
            d.infer_rows(&mut definitions.clone())?;
            if let Some(schemes) = definitions
                .iter()
                .map(|f| f.inferred.get().cloned())
                .collect::<Option<_>>()
            {
                let _ = cache.set(schemes);
            }
        }
        d.bundled.import_console(console, fmt, &d.globals);
        Ok(d)
    }
}
