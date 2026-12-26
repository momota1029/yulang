//! §9. Infer a parser value and its captures in the same order in
//! which the parse handler executes them. Only patterns discharge
//! the local parse operations at the point of matching.
use super::*;

impl Source<'_, '_> {
    // The input row is latent until the unit argument is applied.
    // Calling the rule consumes the same typed slots as a pattern, and
    // only the surrounding parse handler discharges its operations.
    pub(super) fn parser_plan(&mut self, plan: rule::Plan, site: &Node) -> Option<Id> {
        let row = self.g.row();
        let fields = match plan {
            rule::Plan::Static(p) => {
                self.parse_operations(&["source", "advance", "expected"], row, site)
                    .ok()?;
                self.static_fields(&p)
            }
            rule::Plan::Action(parts) => self.parser_fields(parts, row, site).ok()?,
        };
        let input = self.g.literal(Bound::UNIT);
        let output = self.parser_result(fields);
        Some(self.g.arrow(input, output, row))
    }

    fn static_fields(
        &mut self,
        p: &crate::recursive::branch::recognizer::Rule,
    ) -> rule::Captures<Id> {
        let values = (0..p.names.len() + p.positional)
            .map(|_| self.g.literal(Bound::scalar(Base::Str)))
            .collect();
        rule::static_result(p, values)
    }

    fn parser_result(&mut self, fields: rule::Captures<Id>) -> Id {
        let fields = match fields {
            rule::Captures::Unit => return self.g.literal(Bound::UNIT),
            rule::Captures::Single(value) => return value,
            rule::Captures::Tuple(values) => values
                .into_iter()
                .enumerate()
                .map(|(i, v)| (Field::Index(i), v))
                .collect(),
            rule::Captures::Record(values) => values
                .into_iter()
                .map(|(k, v)| (Field::Name(k), v))
                .collect(),
        };
        let result = self.g.port();
        self.g.product(result, fields, true);
        result
    }

    fn parse_operations(&mut self, names: &[&str], row: Id, site: &Node) -> Check<()> {
        let catalog = &self.d.effects.catalog;
        let owner = "std::text::parse::parse";
        let scope = self.d.parse_scope(site)?;
        for &name in names {
            let id = catalog
                .operation(owner, name, scope)?
                .ok_or_else(|| unsupported(site))?;
            let (operation, _, _) = catalog
                .strict_operation(id, owner, scope)
                .ok_or_else(|| unsupported(site))?;
            self.g.emit(operation, row);
        }
        Ok(())
    }

    pub(super) fn parser_fields(
        &mut self,
        parts: rule::Choices,
        row: Id,
        site: &Node,
    ) -> Check<rule::Captures<Id>> {
        use crate::recursive::branch::recognizer::{Atom, Repeat};
        use rule::{Captures, Piece};
        let mut merged = None;
        let mut trial = parts.len() > 1;
        let mut source = false;
        let mut lazy = false;
        let mut character = false;
        for path in parts {
            let slots = path.lower(|piece, repeat| {
                source |= matches!(piece, Piece::Primitive(_))
                    || repeat != Repeat::One && repeat != Repeat::Optional;
                lazy |= repeat.lazy();
                character |= repeat == Repeat::Span;
                trial |= repeat != Repeat::One;
                let item = match piece {
                    Piece::Call(name, node, _) => {
                        let parser = self
                            .name(&name, &node, row)
                            .ok_or_else(|| unsupported(&node))?;
                        let unit = self.g.literal(Bound::UNIT);
                        self.g.call(parser, unit, None, row)
                    }
                    Piece::Group(parts) => {
                        let fields = self.parser_fields(parts, row, site)?;
                        self.parser_result(fields)
                    }
                    Piece::Primitive(Atom::Rule(p)) => {
                        let fields = self.static_fields(&p);
                        self.parser_result(fields)
                    }
                    Piece::Primitive(Atom::Token(_)) => self.g.literal(Bound::UNIT),
                    Piece::Primitive(_) => self.g.literal(Bound::scalar(Base::Str)),
                };
                Ok(match repeat {
                    Repeat::One | Repeat::Span => item,
                    Repeat::Optional => {
                        let owner = self
                            .d
                            .lib
                            .exports
                            .owner("opt")
                            .ok_or_else(|| unsupported(site))?;
                        self.g.enumeration(owner, "opt", &[item], true)
                    }
                    _ => self.g.list(item, true),
                })
            })?;
            let fields = slots.captures();
            merged = Some(match (merged, fields) {
                (None, fields) => fields,
                (Some(Captures::Record(mut a)), Captures::Record(mut b)) => {
                    // Resolution checked that every branch binds these names.
                    a.sort_by(|x, y| x.0.cmp(&y.0));
                    b.sort_by(|x, y| x.0.cmp(&y.0));
                    for ((_, left), (_, right)) in a.iter_mut().zip(b) {
                        *left = self.g.join_values(*left, right);
                    }
                    Captures::Record(a)
                }
                (Some(a), b) => {
                    let a = self.parser_result(a);
                    let b = self.parser_result(b);
                    Captures::Single(self.g.join_values(a, b))
                }
            });
        }
        if source {
            self.parse_operations(&["source", "advance", "expected"], row, site)?;
        }
        if trial {
            self.parse_operations(&["snapshot", "restore"], row, site)?;
        }
        if lazy {
            self.parse_operations(&["eof"], row, site)?;
        }
        if character {
            self.parse_operations(&["item"], row, site)?;
        }
        merged.ok_or_else(|| unsupported(site))
    }
}
