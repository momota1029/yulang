//! §7.6. Keep the outer constructors pending until the selected arm
//! tells us which spaces will be exposed. No rendered string is parsed.
use super::super::super::product::{Rendering, append, join, text};
use super::*;

impl Driver<'_> {
    pub(in super::super::super) fn show_constructor(
        &mut self,
        value: &Data,
        site: &Node,
        mode: Rendering,
        parents: &mut Vec<String>,
    ) -> Check<Expr> {
        let (tag, arg) = match value {
            Data::ListView(xs) => return self.render_view(xs, site, mode, parents),
            Data::Variant(i, origin) => {
                let rendered = self.dispatch_variant(*i, origin.clone(), site, |d, v| {
                    let e = d.show_constructor(&v, site, mode, parents)?;
                    Ok(d.store(Base::Str, e))
                })?;
                return rendered.require(Base::Str, site);
            }
            Data::Symbol(Tag::Symbol(_), _) => return Err(unsupported(site)),
            Data::Range(range) => {
                return self.show_constructor(&self.range_value(range, site)?, site, mode, parents);
            }
            Data::Symbol(tag, arg) => (tag, arg.as_deref()),
            _ => return Ok(wrap(parents, self.render(value, site, mode)?, bare(value))),
        };
        if let Tag::Enum(key) = tag
            && self.types.unary(*key) != arg.is_some()
        {
            return Err(error(site, Cause::Arity));
        }
        let (owner, label) = self.tag_name(tag, site)?;
        let (name, inner) = match mode {
            Rendering::Debug => (format!("{owner}::{label}"), Rendering::Debug),
            _ => (label.to_owned(), Rendering::Argument),
        };
        let Some(arg) = arg else {
            return Ok(wrap(parents, text(&name), false));
        };

        parents.push(name);
        let result = match (tag, arg) {
            (Tag::Enum(_), Data::Record(None, fields))
                if self.attached.variants.contains_key(tag) =>
            {
                let shape = self.shapes[&self.attached.variants[tag]].clone();
                wrap(
                    parents,
                    self.render_record(
                        None,
                        fields,
                        shape.ordered.iter().map(|(k, _)| k),
                        site,
                        inner,
                    )?,
                    false,
                )
            }
            (Tag::Error(id), Data::Record(None, fields)) => {
                let Payload::Record(types) = self.effects.catalog.signature(*id).clone() else {
                    return Err(mismatch(site));
                };
                let labels = types.iter().map(|(label, _)| label);
                wrap(
                    parents,
                    self.render_record(None, fields, labels, site, inner)?,
                    false,
                )
            }
            // The packet is a tuple even for separate arguments. Only
            // unpack declared products, never a tuple passed to e.g. ok.
            (_, Data::Tuple(items))
                if matches!(tag,Tag::Error(id) if matches!(self.effects.catalog.signature(*id), Payload::Tuple(_)))
                    || matches!(tag,Tag::Enum(k) if self.types.view_branch(*k) || self.attached.variants.get(tag).is_some_and(|key| self.shapes[key].ordered.len()>1)) =>
            {
                // Packet columns are scalars, paths or delimited products.
                let grouped = items.iter().any(bare);
                let mut parts = Vec::new();
                for (i, item) in items.iter().enumerate() {
                    if i > 0 {
                        parts.push(text(if grouped { ", " } else { " " }));
                    }
                    parts.push(self.render(item, site, inner)?);
                }
                wrap(parents, join(parts.into_iter()), grouped)
            }
            _ => self.show_constructor(arg, site, inner, parents)?,
        };
        parents.pop();
        Ok(result)
    }
}

// The name in a named record precedes its opening brace. Spaces in
// strings, tuples, lists and anonymous records are already delimited.
fn bare(value: &Data) -> bool {
    matches!(value, Data::Record(Some(owner), _) if owner != super::super::super::text::PATH)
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
