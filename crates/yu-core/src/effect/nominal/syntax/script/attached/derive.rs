//! §6.1–3. Resolve a derive request once, before solving any body.
//! The nominal layout is shared by the solver and specialization.
use super::*;
use std::ops::Range;

#[derive(Clone, Debug)]
pub(super) struct Equality {
    fields: Vec<String>,
    via: Option<Range<usize>>,
    role: Range<usize>,
    parameters: Vec<bool>,
}

impl Layout {
    pub fn equality_fields(&self) -> Option<&[String]> {
        let eq = self.equality.as_ref()?;
        debug_assert!(self.equality_via_range().is_none() || eq.fields.len() == 1);
        Some(&eq.fields)
    }

    pub fn equality_via_range(&self) -> Option<Range<usize>> {
        self.equality.as_ref()?.via.clone()
    }

    pub fn equality_range(&self) -> Option<Range<usize>> {
        Some(self.equality.as_ref()?.role.clone())
    }

    pub fn equality_parameter(&self, index: usize) -> bool {
        self.equality
            .as_ref()
            .is_some_and(|eq| eq.parameters[index])
    }
}

impl Catalog {
    pub(in super::super) fn derive(&mut self, name: &str, shape: &Shape, node: &Node) -> Check<()> {
        for clause in node.children().filter(|n| n.kind() == K::DerivesClause) {
            self.derive_clause(name, shape, &clause)?;
        }
        Ok(())
    }

    fn derive_clause(&mut self, name: &str, shape: &Shape, clause: &Node) -> Check<()> {
        for item in clause.children().filter(|n| n.kind() == K::TypeExpression) {
            let role = identifier(&item)?;
            let mut path = item.children();
            let standard = if let Some(first) = path.next() {
                let (module, tail) = linked::member(role, first, path)?;
                module == "std::core::cmp" && identifier(&tail)? == Arithmetic::Eq.role()
            } else {
                self.cmp && !self.roles.contains_key(&role) && role == Arithmetic::Eq.role()
            };
            if !standard {
                continue;
            }
            let layout = Arc::make_mut(self.layouts.get_mut(name).unwrap());
            if layout.equality_range().is_some() {
                return Err(error(&item, Cause::Ambiguous(Arithmetic::Eq.role().into())));
            }
            // Only the via target is a direct identifier. Role names belong
            // to TypeExpression children. Keep the target span for later
            // dictionary checks, even for fields with no scalar column.
            let (fields, via) =
                if let Some(target) = tokens(clause).find(|t| t.kind() == K::Identifier) {
                    let field = target.text().to_owned();
                    let span = target.text_range();
                    let range = usize::from(span.start())..usize::from(span.end());
                    if !shape.types.contains_key(&field) {
                        return Err(Diagnostic {
                            range,
                            source: None,
                            cause: Cause::UnknownDeriveField {
                                owner: name.to_owned(),
                                field,
                            },
                            constructor: None,
                        });
                    }
                    (vec![field], Some(range))
                } else {
                    (
                        shape.ordered.iter().map(|(key, _)| key.clone()).collect(),
                        None,
                    )
                };
            // A non-scalar sibling can prevent a full column layout. The
            // selected parameter is still known from the declaration.
            let mut parameters = vec![false; layout.arity];
            for field in &fields {
                let ty = &shape.types[field];
                if ty.first_child().is_none()
                    && let Ok(var) = acts::variable(ty)
                {
                    parameters[shape.vars[&var]] = true;
                }
            }
            let start = tokens(&item)
                .next()
                .ok_or_else(|| unsupported(&item))?
                .text_range()
                .start();
            let role = usize::from(start)..usize::from(item.text_range().end());
            layout.equality = Some(Equality {
                fields,
                via,
                role,
                parameters,
            });
        }
        Ok(())
    }
}
