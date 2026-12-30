//! §7.6. Keep the outer constructors pending until the selected arm
//! tells us which spaces will be exposed. No rendered string is parsed.
use super::super::super::product::{QuotedRecord, Rendering, append, join, text};
use super::*;

impl Driver<'_> {
    pub(in super::super::super) fn show_constructor(
        &mut self,
        value: &Data,
        site: &Node,
        mode: Rendering,
        parents: &mut Vec<String>,
    ) -> Check<Expr> {
        self.render_constructor(value, site, mode, parents, false)
            .map(|shown| shown.0)
    }

    // Carry the outer-space bit only when this value is a packet
    // column. A dynamic carrier selects both parts in the same arm.
    pub(in super::super::super) fn render_constructor(
        &mut self,
        value: &Data,
        site: &Node,
        mode: Rendering,
        parents: &mut Vec<String>,
        track: bool,
    ) -> Check<(Expr, Option<Expr>)> {
        let (tag, arg) = match value {
            Data::ListView(xs) => return self.render_view(xs, site, mode, parents, track),
            Data::Variant(i, _) if self.renderable_tree(*i) => {
                let (body, space) = self.render_tree(*i, site, mode)?;
                return Ok(wrap_shown(parents, body, space, track));
            }
            Data::Variant(i, origin) => {
                let rendered = self.dispatch_variant(*i, origin.clone(), site, |d, v| {
                    let shown = d.render_constructor(&v, site, mode, parents, track)?;
                    Ok(d.store_constructor_rendering(shown))
                })?;
                return Self::read_constructor_rendering(rendered, track, site);
            }
            Data::Choice(i) if self.has_item_children(*i, site)? => {
                let (body, space) = self.render_item_tree(*i, site, mode)?;
                return Ok(wrap_shown(parents, body, space, track));
            }
            Data::Choice(i) => {
                let rendered = self.dispatch(*i, site, |d, v| {
                    let shown = d.render_constructor(&v, site, mode, parents, track)?;
                    Ok(d.store_constructor_rendering(shown))
                })?;
                return Self::read_constructor_rendering(rendered, track, site);
            }
            Data::Symbol(Tag::Symbol(_), _) => return Err(unsupported(site)),
            Data::Range(range) => {
                return self.render_constructor(
                    &self.range_value(range, site)?,
                    site,
                    mode,
                    parents,
                    track,
                );
            }
            Data::Symbol(tag, arg) => (tag, arg.as_deref()),
            Data::Dense(_) => {
                // Both dense forms print their name, a space, and a
                // bracketed payload. Only the first space is exposed.
                let shown = self.render(value, site, mode)?;
                return Ok(wrap_shown(parents, shown, bit(true), track));
            }
            _ => {
                return match self.quoted_record(value, site, mode)? {
                    Some(QuotedRecord::Via(field)) => {
                        self.render_constructor(field, site, mode, parents, track)
                    }
                    Some(QuotedRecord::Direct(form)) => {
                        let (shown, space) = self.render_record_form(form, site, mode)?;
                        Ok(wrap_shown(parents, shown, bit(space), track))
                    }
                    None => Ok(wrap_shown(
                        parents,
                        self.render(value, site, mode)?,
                        bit(false),
                        track,
                    )),
                };
            }
        };
        if let Tag::Enum(key) = tag
            && self.types.unary(*key) != arg.is_some()
        {
            return Err(error(site, Cause::Arity));
        }
        let (owner, label) = self.shown_name(tag, site)?;
        let (name, inner) = match mode {
            Rendering::Debug => (format!("{owner}::{label}"), Rendering::Debug),
            _ => (label.to_owned(), Rendering::Argument),
        };
        let Some(arg) = arg else {
            return Ok(wrap_shown(parents, text(&name), bit(false), track));
        };

        parents.push(name);
        let result = match (tag, arg) {
            (Tag::Enum(_), Data::Record(None, fields))
                if self.attached.variants.contains_key(tag) =>
            {
                let shape = self.shapes[&self.attached.variants[tag]].clone();
                wrap_shown(
                    parents,
                    self.render_record(
                        None,
                        fields,
                        shape.ordered.iter().map(|(k, _)| k),
                        site,
                        inner,
                    )?,
                    bit(false),
                    track,
                )
            }
            (Tag::Error(id), Data::Record(None, fields)) => {
                let Payload::Record(types) = self.effects.catalog.signature(*id).clone() else {
                    return Err(mismatch(site));
                };
                let labels = types.iter().map(|(label, _)| label);
                wrap_shown(
                    parents,
                    self.render_record(None, fields, labels, site, inner)?,
                    bit(false),
                    track,
                )
            }
            // The packet is a tuple even for separate arguments. Only
            // unpack declared products, never a tuple passed to e.g. ok.
            (_, Data::Tuple(items))
                if matches!(tag,Tag::Error(id) if matches!(self.effects.catalog.signature(*id), Payload::Tuple(_)))
                    || matches!(tag,Tag::Enum(k) if self.types.view_branch(*k) || self.attached.variants.get(tag).is_some_and(|key| self.shapes[key].ordered.len()>1)) =>
            {
                let (body, grouped) = self.render_constructor_columns(items, site, inner)?;
                wrap_shown(parents, body, grouped, track)
            }
            _ => self.render_constructor(arg, site, inner, parents, track)?,
        };
        parents.pop();
        Ok(result)
    }

    // The child was rendered on the explicit packet stack. Group its
    // result by the same §7.6 rule as a statically nested constructor.
    pub(in super::super) fn wrap_item(
        &self,
        tag: &Tag,
        body: Expr,
        exposed: Expr,
        mode: Rendering,
        site: &Node,
    ) -> Check<(Expr, Expr)> {
        let (owner, label) = self.shown_name(tag, site)?;
        let name = match mode {
            Rendering::Debug => format!("{owner}::{label}"),
            _ => label.to_owned(),
        };
        let (body, space) = wrap_shown(&[name], body, exposed, true);
        Ok((body, space.unwrap()))
    }

    fn render_constructor_columns(
        &mut self,
        items: &[Data],
        site: &Node,
        mode: Rendering,
    ) -> Check<(Expr, Expr)> {
        let mut dynamic = Vec::new();
        let mut known = false;
        let mut painted = Vec::with_capacity(items.len());
        for item in items {
            let (part, exposed) =
                self.render_constructor(item, site, mode, &mut Vec::new(), true)?;
            painted.push(part);
            match exposed.ok_or_else(|| mismatch(site))? {
                Expr::Literal(Value::Bit(value)) => known |= value,
                value => dynamic.push((value, bit(true))),
            }
        }
        let grouped = if known || dynamic.is_empty() {
            bit(known)
        } else {
            self.store(Base::Bool, Expr::Select(dynamic, Box::new(bit(false))))
                .require(Base::Bool, site)?
        };
        let separator = match grouped {
            Expr::Literal(Value::Bit(true)) => text(", "),
            Expr::Literal(Value::Bit(false)) => text(" "),
            _ => choose(grouped.clone(), text(", "), text(" ")),
        };
        let mut parts = Vec::new();
        for part in painted {
            if !parts.is_empty() {
                parts.push(separator.clone());
            }
            parts.push(part);
        }
        let mut body = join(parts.into_iter());
        if !matches!(grouped, Expr::Literal(_)) {
            // A dynamic wrapper uses this body in both format branches.
            // Keep the body in one slot rather than duplicating subtrees.
            body = self.store(Base::Str, body).require(Base::Str, site)?;
        }
        Ok((body, grouped))
    }

    pub(in super::super::super) fn store_constructor_rendering(
        &mut self,
        (shown, exposed): (Expr, Option<Expr>),
    ) -> Data {
        let shown = self.store(Base::Str, shown);
        match exposed {
            None => shown,
            Some(edge) => Data::Tuple(vec![shown, self.store(Base::Bool, edge)].into()),
        }
    }

    pub(in super::super::super) fn read_constructor_rendering(
        shown: Data,
        track: bool,
        site: &Node,
    ) -> Check<(Expr, Option<Expr>)> {
        if !track {
            return Ok((shown.require(Base::Str, site)?, None));
        }
        let Data::Tuple(items) = shown else {
            return Err(mismatch(site));
        };
        let [shown, exposed] = items.as_ref() else {
            return Err(mismatch(site));
        };
        Ok((
            shown.clone().require(Base::Str, site)?,
            Some(exposed.clone().require(Base::Bool, site)?),
        ))
    }
}

fn bit(value: bool) -> Expr {
    Expr::Literal(Value::Bit(value))
}

fn choose(test: Expr, yes: Expr, no: Expr) -> Expr {
    Expr::Branch(Box::new(test), Box::new(yes), Box::new(no))
}

fn wrap_shown(
    parents: &[String],
    content: Expr,
    exposed: Expr,
    track: bool,
) -> (Expr, Option<Expr>) {
    let odd = !parents.len().is_multiple_of(2);
    let (wrapped, exposed) = match exposed {
        Expr::Literal(Value::Bit(space)) => (
            wrap(parents, content, space),
            track.then(|| bit(space ^ odd)),
        ),
        expression => {
            let wrapped = if parents.is_empty() {
                content
            } else {
                choose(
                    expression.clone(),
                    wrap(parents, content.clone(), true),
                    wrap(parents, content, false),
                )
            };
            let exposed = track.then(|| {
                if odd {
                    choose(expression, bit(false), bit(true))
                } else {
                    expression
                }
            });
            (wrapped, exposed)
        }
    };
    (wrapped, exposed)
}

// Each application flips the bit: parentheses hide the inner spaces,
// whereas a space between name and payload is exposed. Emit the whole
// prefix and suffix at once, even for a long chain of unary constructors.
fn wrap(parents: &[String], content: Expr, bare_space: bool) -> Expr {
    if parents.is_empty() {
        return content;
    }
    let mut closing = 0;
    let mut prefix = String::new();
    for (i, name) in parents.iter().enumerate() {
        prefix.push_str(name);
        let inner = parents.len() - i - 1;
        if bare_space ^ !inner.is_multiple_of(2) {
            closing += 1;
            prefix.push('(');
        } else {
            prefix.push(' ');
        }
    }
    let result = append(text(&prefix), content);
    if closing == 0 {
        result
    } else {
        append(result, text(&")".repeat(closing)))
    }
}
