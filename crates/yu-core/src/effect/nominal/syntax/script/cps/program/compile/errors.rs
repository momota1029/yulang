//! §5.7, §8. A constructor and a request have the same payload.
//! Compiling the two helpers uses only shallow, non-resuming arms.
//! A promotion issues the new request after removing its own delimiter.
use super::*;

#[derive(Clone, Copy)]
struct Variant {
    operation: usize,
    tag: u32,
    payload: bool,
}

#[derive(Default)]
pub(super) struct Errors {
    entries: FxHashMap<String, Variant>,
    families: FxHashMap<String, Vec<Variant>>,
    links: FxHashMap<String, Vec<(String, Variant)>>,
    helpers: FxHashMap<(String, bool), u32>,
    fields: FxHashMap<u32, u32>,
}

type Route = (Variant, Option<Variant>);

impl Compiler<'_> {
    pub(super) fn declare_error(&mut self, n: &Node) -> Check<()> {
        self.declare_error_as(n, identifier(n)?)
    }

    pub(super) fn declare_error_as(&mut self, n: &Node, owner: String) -> Check<()> {
        self.declare_enum_as(n, owner.clone())?;
        let parent = self.parent(&owner);
        let mut ops = FxHashMap::default();
        for part in n.children().filter(|x| x.kind() == K::EnumVariant) {
            let name = identifier(&part)?;
            let key = variants::qualified(Some(&owner), &name);
            let tag = self.labels[&key];
            let operation = self.p.parents.len();
            let entry = Variant {
                operation,
                tag,
                payload: part.first_child().is_some(),
            };
            let label =
                Arc::get_mut(&mut self.p.tags[tag as usize]).ok_or_else(|| unsupported(n))?;
            label.error = Some(operation);
            self.errors.entries.insert(key, entry);
            self.errors
                .families
                .entry(owner.clone())
                .or_default()
                .push(entry);
            if tokens(&part).any(|t| t.kind() == K::FromKw) {
                let target = identifier(&one(&part, K::TypeExpression)?)?;
                self.errors
                    .links
                    .entry(owner.clone())
                    .or_default()
                    .push((target, entry));
            }
            ops.insert(name, operation);
            self.p.parents.push(parent);
            let argument = self.tag_payload(&part)?;
            self.p.ports.push(Port {
                argument,
                reply: None,
            });
        }
        self.operations.insert(owner, ops);
        Ok(())
    }

    pub(super) fn error_member(
        &mut self,
        owner: &str,
        name: &str,
        head: &Node,
        tails: &mut &[Node],
        d: usize,
    ) -> Check<Option<Src>> {
        if !self.errors.families.contains_key(owner) {
            return Ok(None);
        }
        let wrap = name == "wrap";
        if !wrap && name != "up" {
            let key = variants::qualified(Some(owner), name);
            let Some(&entry) = self.errors.entries.get(&key) else {
                return Ok(None);
            };
            let field = tails.first().is_some_and(|n| n.kind() == K::FieldTail);
            let form = self.facts.error_values.get(head);
            let value = form.is_some() || (!entry.payload && field);
            // The derived operation consumes a constructor with separate
            // fields. An ordinary request or bound value takes one tuple.
            let arity = self.p.tags[entry.tag as usize].grants.len();
            if arity > 1 && matches!(form, Some(super::super::super::ErrorValue::Fields)) {
                let id = if let Some(&id) = self.errors.fields.get(&entry.tag) {
                    id
                } else {
                    let shapes = match &self.p.ports[entry.operation].argument {
                        Some(Shape::Tuple(fields)) => fields.to_vec(),
                        None => vec![None; arity],
                        _ => return Err(unsupported(head)),
                    };
                    let id = self.product_constructor(entry.tag, shapes)?;
                    self.errors.fields.insert(entry.tag, id);
                    id
                };
                return Ok(Some(Src::Function(id)));
            }
            if !entry.payload {
                if let Some((first, rest)) = tails.split_first()
                    && first.kind() == K::CallTail
                    && acts::empty_call(first).is_ok()
                {
                    *tails = rest;
                }
                let dst = self.top;
                return Ok(Some(if value {
                    self.constructor(&key, false)
                } else {
                    self.produce(dst, Instr::Send(dst, entry.operation, Src::Unit))
                }));
            }
            return Ok(Some(if value {
                self.constructor(&key, true)
            } else {
                Src::Operation(entry.operation as u32)
            }));
        }
        let key = (owner.to_string(), wrap);
        if let Some(&id) = self.errors.helpers.get(&key) {
            return Ok(Some(Src::Function(id)));
        }
        let mut routes = Vec::new();
        if let Some(links) = self.errors.links.get(owner) {
            for (source, via) in links {
                let inputs = self
                    .errors
                    .families
                    .get(source)
                    .ok_or_else(|| unsupported(head))?;
                routes.extend(inputs.iter().map(|&x| (x, Some(*via))));
            }
        }
        if wrap {
            routes.extend(self.errors.families[owner].iter().map(|&x| (x, None)));
        }
        let mut param = bindings::Param::transparent();
        param.delayed = true;
        let id = self.reserve(std::slice::from_ref(&param));
        let f = self.function_code(id, &[param], None, None, d, |c| {
            c.error_handler(&routes, wrap, |c| Ok(c.call(c.top, Src::Local(1), &[])))
        })?;
        self.errors.helpers.insert(key, id);
        Ok(Some(f))
    }

    pub(super) fn lifted_body(&mut self, body: &Node, d: usize) -> Check<Src> {
        let Some(links) = self.facts.lifts.get(body) else {
            return self.expr(body, d);
        };
        let mut routes = Vec::new();
        for (from, to) in links {
            let entries = &self.errors.entries;
            let (&op, &via) = entries
                .get(from)
                .zip(entries.get(to))
                .ok_or_else(|| unsupported(body))?;
            routes.push((op, Some(via)));
        }
        self.error_handler(&routes, false, |c| c.expr(body, d))
    }

    fn error_handler(
        &mut self,
        routes: &[Route],
        wrap: bool,
        action: impl FnOnce(&mut Self) -> Check<Src>,
    ) -> Check<Src> {
        let table = self.p.handlers.len();
        let dst = self.top;
        self.p.handlers.push(Handler::default());
        self.emit(Instr::Enter(table, dst));
        let x = action(self)?;
        self.emit(Instr::Leave(x));
        let value = Src::Local(dst);
        let mut done = Vec::new();
        for &(source, via) in routes {
            let pc = self.p.code.len();
            self.p.handlers[table].arms.push(Arm {
                operation: source.operation,
                pc,
                keep: false,
                transfer: None,
                shallow: None,
            });
            self.emit(Instr::Tag(dst, source.tag, source.payload.then_some(value)));
            if let Some(via) = via {
                if wrap {
                    self.emit(Instr::Tag(dst, via.tag, Some(value)));
                } else {
                    self.emit(Instr::Send(dst, via.operation, value));
                }
            }
            if wrap {
                let err = self.constructor("result::err", true);
                self.call(dst, err, &[value]);
            }
            done.push(self.emit(Instr::Jump(0)));
        }
        self.p.handlers[table].normal = self.p.code.len();
        if wrap {
            let ok = self.constructor("result::ok", true);
            self.call(dst, ok, &[value]);
        }
        for jump in done {
            self.patch(jump)
        }
        self.top = dst + 1;
        Ok(value)
    }
}
