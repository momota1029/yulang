//! Defunctionalize values returned by handler arms. The VM keeps a tag
//! and frozen slots. Only the compiler needs the typed code alternatives.
use super::*;
use crate::recursive::branch::handlers::{Closing, Source};

#[derive(Clone)]
pub(super) struct Alternative {
    tag: usize,
    body: Data,
}

impl Driver<'_> {
    fn opaque(&mut self, kind: Kind) -> usize {
        let i = self.transfer_cell(Expr::Literal(Value::Bit(false)));
        self.publish[i] = Event::Opaque(kind);
        i
    }

    pub(super) fn close_value(&mut self, mut value: Data, site: &Node) -> Check<Port> {
        let mut indices = HashMap::new();
        let mut layout = Vec::new();
        relocate(&mut value, site, &mut |s| {
            *indices.entry(s).or_insert_with(|| {
                layout.push(s);
                layout.len() - 1
            })
        })?;
        let to = self.opaque(Kind::Closure);
        let tag = self.steps.len();
        self.emit_control(Control::Closing(Closing::Pack { layout, to }));
        self.effects
            .closures
            .insert(to, Rc::from([Alternative { tag, body: value }]));
        Ok(Port::Closure(to))
    }

    pub(super) fn copy_closure(&mut self, from: usize, site: &Node) -> Check<usize> {
        let variants = self
            .effects
            .closures
            .get(&from)
            .ok_or_else(|| unsupported(site))?
            .clone();
        let to = self.opaque(Kind::Closure);
        self.effects.closures.insert(to, variants);
        Ok(to)
    }

    pub(super) fn join_closures(&mut self, values: &[Port], site: &Node) -> Check<Port> {
        let mut all = std::collections::BTreeMap::new();
        for p in values {
            let Port::Closure(i) = p else {
                return Err(mismatch(site));
            };
            let variants = self
                .effects
                .closures
                .get(i)
                .ok_or_else(|| unsupported(site))?;
            for v in variants.iter() {
                all.entry(v.tag).or_insert_with(|| v.clone());
            }
        }
        let i = self.opaque(Kind::Closure);
        self.effects.closures.insert(i, all.into_values().collect());
        Ok(Port::Closure(i))
    }

    // Each argument has been evaluated once. Specialize every possible
    // target for inference, then join just the result of the selected one.
    pub(in super::super) fn dispatch(
        &mut self,
        from: usize,
        site: &Node,
        mut apply: impl FnMut(&mut Self, Data) -> Check<Data>,
    ) -> Check<Data> {
        let variants = self
            .effects
            .closures
            .get(&from)
            .ok_or_else(|| unsupported(site))?
            .clone();
        let mut arms = Vec::new();
        for (n, v) in variants.iter().enumerate() {
            let hit = (n + 1 < variants.len())
                .then(|| self.transfer_cell(Expr::Literal(Value::Bit(false))));
            let first = self.cells.len();
            let Some(Step::Handler(op)) = self.steps.get(v.tag) else {
                return Err(unsupported(site));
            };
            let Control::Closing(Closing::Pack { layout, .. }) = op.as_ref() else {
                return Err(unsupported(site));
            };
            for s in layout.clone() {
                match s {
                    Source::Cell(i) => match Event::kind(&self.publish, i) {
                        Kind::Scalar => self.transfer_cell(Expr::Read(i + 1)),
                        Kind::List => self.list_slot(Expr::Read(i + 1)),
                        Kind::Closure => self.copy_closure(i, site)?,
                        kind => self.opaque(kind),
                    },
                    Source::Answer(id) => self.opaque(Kind::Answer(id)),
                };
            }
            let mut body = v.body.clone();
            relocate(&mut body, site, &mut |s| {
                let Source::Cell(i) = s else {
                    unreachable!("packed answers have a field")
                };
                first + i
            })?;
            self.emit_control(Control::Closing(Closing::Open {
                from,
                tag: v.tag,
                first,
                hit,
            }));
            if let Some(flag) = hit {
                let test = self.unless(Data::Scalar(Base::Bool, Expr::Read(flag + 1)), site)?;
                let value = apply(self, body)?;
                let skip = self.steps.len();
                self.steps.push(Step::Jump(usize::MAX));
                self.patch(test);
                arms.push((test, skip, value));
            } else {
                let mut result = apply(self, body)?;
                for (test, skip, value) in arms.into_iter().rev() {
                    self.patch(skip);
                    result = self.merge(test, value, result, site)?;
                }
                return Ok(result);
            }
        }
        Err(unsupported(site))
    }
}

// First rewrite absolute registers and live answers to field offsets.
// On entry these offsets are rebased to new registers. Literal values,
// lexical names, weak keys and the identities of references stay shared.
fn relocate(value: &mut Data, site: &Node, map: &mut impl FnMut(Source) -> usize) -> Check<()> {
    match value {
        Data::Scalar(_, expr) | Data::Inferred(expr) => relocate_expr(expr, site, map)?,
        Data::Sequence(i) | Data::Closure(i) => *i = map(Source::Cell(*i)),
        Data::Resume(k) => {
            let k = Rc::make_mut(k);
            k.source = Some(map(k.source.map_or(Source::Answer(k.owner), Source::Cell)));
        }
        Data::Lambda(local, _) | Data::Continuation(local, _, _) => {
            relocate_env(Rc::make_mut(local), site, map)?
        }
        Data::Partial(p) => relocate_env(&mut Rc::make_mut(p).local, site, map)?,
        Data::Callback(cb) => relocate(&mut Rc::make_mut(cb).callee, site, map)?,
        Data::Restricted(_, body) | Data::Symbol(_, Some(body)) => {
            relocate(Rc::make_mut(body), site, map)?
        }
        Data::Tuple(items) | Data::List(items) => {
            for item in Rc::make_mut(items) {
                relocate(item, site, map)?;
            }
        }
        Data::Record(_, fields) => relocate_fields(Rc::make_mut(fields), site, map)?,
        Data::Range(r) => {
            relocate_expr(&mut r.start, site, map)?;
            if let Some(end) = &mut r.end {
                relocate_expr(end, site, map)?;
            }
        }
        Data::Cell(cell) => relocate_expr(&mut Rc::make_mut(cell).selected, site, map)?,
        Data::Function(_)
        | Data::Symbol(_, None)
        | Data::Parser(_)
        | Data::Handler(_)
        | Data::Never(_)
        | Data::Label(_) => (),
    }
    Ok(())
}

fn relocate_expr(expr: &mut Expr, site: &Node, map: &mut impl FnMut(Source) -> usize) -> Check<()> {
    match expr {
        Expr::Read(i) => *i = map(Source::Cell(*i - 1)) + 1,
        Expr::Literal(_) => (),
        _ => return Err(unsupported(site)),
    }
    Ok(())
}

fn relocate_env(env: &mut Env, site: &Node, map: &mut impl FnMut(Source) -> usize) -> Check<()> {
    if let Some((_, data)) = &mut env.marker {
        relocate(data, site, map)?;
    }
    relocate_fields(&mut env.names, site, map)
}

fn relocate_fields(
    fields: &mut Fields,
    site: &Node,
    map: &mut impl FnMut(Source) -> usize,
) -> Check<()> {
    let mut ordered: Vec<_> = fields.iter_mut().collect();
    ordered.sort_unstable_by_key(|(name, _)| *name);
    for (_, value) in ordered {
        relocate(value, site, map)?;
    }
    Ok(())
}
