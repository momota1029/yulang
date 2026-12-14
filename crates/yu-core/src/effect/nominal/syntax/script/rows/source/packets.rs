//! §5.1–5.2. A send must supply the declared fields. The handler
//! sees exactly those fields, in the declaration's order, even if no
//! request reaches it. See Fresh.Effect.Packet and ScriptRows.Clauses.
use super::super::super::super::branch::decision::pattern::Pattern;
use super::*;

type Bindings = std::collections::HashSet<String>;

pub(super) struct Frame {
    pub scope: HashMap<String, Id>,
    bound: Bindings,
    now: Id,
    position: Option<usize>,
    demand: bool,
    pub impossible: bool,
    pub conditional: bool,
    pub open: Vec<(Id, Field)>,
}

impl Frame {
    pub fn new(scope: HashMap<String, Id>, now: Id, position: Option<usize>, demand: bool) -> Self {
        Self {
            scope,
            bound: Bindings::new(),
            now,
            position,
            demand,
            impossible: false,
            conditional: false,
            open: Vec::new(),
        }
    }

    pub fn bound(&self, name: &str) -> bool {
        self.bound.contains(name)
    }
}

impl Source<'_, '_> {
    pub(super) fn packet(&mut self, op: usize, provided: bool) -> Option<Id> {
        let mut fields = Product::new();
        let record = self.g.port();
        self.d
            .effects
            .catalog
            .packet_bounds(op, |key, bound, optional| {
                if optional {
                    self.g
                        .optional
                        .entry(record)
                        .or_default()
                        .insert(key.clone());
                }
                let id = if provided {
                    self.g.literal(bound)
                } else {
                    let id = self.g.port();
                    self.g.require(id, bound);
                    id
                };
                fields.insert(key, id);
            })?;
        self.g.product(record, fields, provided);
        Some(record)
    }

    // A packet has a declared shape. A scrutinee with unknown shape
    // instead receives a demand. A fallthrough pattern only inspects a
    // field if it exists. A last irrefutable pattern can require it.
    pub(super) fn payload_part(&mut self, pat: &Node, id: Id, frame: &mut Frame) -> Option<bool> {
        match single(pat).ok().map(|head| (head.kind(), head)) {
            Some((K::RecordPattern, head)) => self.record_part(&head, id, frame),
            Some((K::ParenthesizedPattern, head)) if syntax::comma(&head) => {
                let mut total = true;
                let demand = self.g.port();
                let mut fields = Product::new();
                for (i, child) in head.children().enumerate() {
                    let key = Field::Index(i);
                    let item = self
                        .g
                        .products
                        .get(&id)
                        .and_then(|f| f.get(&key))
                        .copied()
                        .unwrap_or_else(|| self.g.port());
                    total &= self.payload_part(&child, item, frame)?;
                    fields.insert(key, item);
                }
                self.g.product(demand, fields, false);
                self.g.flow(id, demand);
                Some(total)
            }
            _ => {
                let p = Pattern::read(&self.d.lib.exports, pat).ok()?;
                let total = self.constrain_pattern(&p, id);
                for name in p.binders {
                    self.bind_payload(frame, name, id, pat)?;
                }
                Some(total)
            }
        }
    }

    fn record_part(&mut self, head: &Node, id: Id, frame: &mut Frame) -> Option<bool> {
        let mut total = true;
        let known = self.g.products.contains_key(&id) && !self.g.spreads.contains_key(&id);
        if known && product::tuple(&self.g.products[&id]) {
            return None;
        }
        let mut fields = Product::new();
        let source = if known { id } else { self.g.port() };
        for field in head.children() {
            if field.kind() == K::RecordPatternSpreadItem {
                let child = one(&field, K::Pattern).ok()?;
                total &= self.payload_part(&child, id, frame)?;
                continue;
            }
            if field.kind() != K::RecordPatternField {
                return None;
            }
            let name = identifier(&field).ok()?;
            let key = Field::Name(name.clone());
            let mut parts = field.children().peekable();
            let nested = parts.next_if(|n| n.kind() == K::Pattern);
            let fallback = parts.next_if(|n| n.kind() == K::OperatorChain);
            if parts.next().is_some() {
                return None;
            }
            let present = self
                .g
                .products
                .get(&source)
                .and_then(|fs| fs.get(&key))
                .copied();
            let optional = if known {
                self.g
                    .optional
                    .get(&id)
                    .is_some_and(|keys| keys.contains(&key))
            } else {
                fallback.is_some() || !frame.demand
            };
            if known && present.is_none() && fallback.is_none() {
                frame.impossible = true;
                return Some(false);
            }
            let item = present.unwrap_or_else(|| self.g.port());
            if !known {
                if fields.insert(key.clone(), item).is_some() {
                    return None;
                }
                if optional {
                    self.g
                        .optional
                        .entry(source)
                        .or_default()
                        .insert(key.clone());
                }
            }
            let value = if let Some(body) = fallback {
                if known && present.is_some() && !optional {
                    self.schedule.invalid = Some(self.d.locate(&field, mismatch(&field)));
                    return None;
                }
                let effects = self.g.row();
                let mut nested = Source {
                    params: &frame.scope,
                    position: frame.position,
                    d: self.d,
                    locals: self.locals,
                    g: self.g,
                    dots: self.dots,
                    owner: self.owner,
                    in_arm: true,
                    schedule: self.schedule,
                };
                let default = nested.expr(&body, effects)?;
                if known && present.is_none() {
                    self.g.include(effects, frame.now);
                    default
                } else if optional {
                    self.g
                        .or_else(source, key, item, default, Some((effects, frame.now)))
                } else {
                    item
                }
            } else {
                total &= !optional;
                if optional {
                    if known {
                        frame.conditional = true;
                    } else {
                        frame.open.push((source, key));
                    }
                }
                item
            };
            if let Some(child) = nested {
                total &= self.payload_part(&child, value, frame)?;
            } else {
                self.bind_payload(frame, name, value, &field)?;
            }
            if frame.impossible {
                return Some(false);
            }
        }
        if !known {
            self.g.product(source, fields, false);
            self.g.flow(id, source);
        }
        Some(total)
    }

    fn bind_payload(&mut self, frame: &mut Frame, name: String, id: Id, site: &Node) -> Option<()> {
        if name != "_" {
            if !frame.bound.insert(name.clone()) {
                self.schedule.invalid =
                    Some(self.d.locate(site, error(site, Cause::Duplicate(name))));
                return None;
            }
            frame.scope.insert(name, id);
        }
        Some(())
    }
}
