//! Construct products strictly and keep the latent ports on each
//! component. Destructuring a value imposes a demand on that value.
use super::super::super::product as syntax;
use super::*;

pub(super) fn annotate(
    d: &Driver<'_>,
    g: &mut Graph,
    id: Id,
    group: Node,
    input: bool,
) -> Option<()> {
    let mut fields = Product::new();
    let sample = input.then(|| g.port());
    let mut actual = Product::new();
    for field in group.children() {
        if field.kind() == K::NamedRecordTypeClose {
            continue;
        }
        if field.kind() != K::TypeRecordField {
            return None;
        }
        let (name, optional) = syntax::field_name(&field).ok()?;
        let key = Field::Name(name);
        let bound = primitive(d, &one(&field, K::TypeExpression).ok()?)?;
        let item = g.port();
        g.require(item, bound);
        if fields.insert(key.clone(), item).is_some() {
            return None;
        }
        if let Some(s) = sample {
            // When present, the field must be handled at its declared
            // type. An incompatible test cannot silently force absence.
            actual.insert(key.clone(), g.literal(bound));
            if optional {
                g.optional.entry(s).or_default().insert(key.clone());
            }
        }
        if optional {
            g.optional.entry(id).or_default().insert(key);
        }
    }
    g.product(id, fields, false);
    // The body must accept every instance of the annotated record,
    // including one where none of the optional keys are present.
    if let Some(s) = sample {
        g.product(s, actual, true);
        g.flow(s, id);
    }
    Some(())
}

// Bind patterns left to right while allocating the recursive group.
// Lower each expression after all peer functions have an entry.
pub(super) struct Fallback {
    scope: HashMap<String, Id>,
    body: Node,
    value: Id,
    effects: Id,
}

pub(super) fn bind(
    g: &mut Graph,
    names: &mut HashMap<String, Id>,
    pat: &Node,
    value: Id,
    stage: Id,
    defaults: &mut Vec<Fallback>,
) -> Option<()> {
    let head = single(pat).ok()?;
    let mut fields = Product::new();
    match head.kind() {
        K::IdentifierPattern if tokens(&head).count() == 1 => {
            let name = identifier(&head).ok()?;
            if matches!(name.as_str(), "true" | "false") {
                return None;
            }
            if name != "_" {
                names.insert(name, value);
            }
            return Some(());
        }
        K::ParenthesizedPattern => {
            if head.first_child().is_none() {
                g.require(value, Bound::UNIT);
                return Some(());
            }
            if !syntax::comma(&head)
                && let Ok(p) = one(&head, K::Pattern)
            {
                return bind(g, names, &p, value, stage, defaults);
            }
            for (i, p) in head.children().enumerate() {
                let item = g.port();
                bind(g, names, &p, item, stage, defaults)?;
                fields.insert(Field::Index(i), item);
            }
        }
        K::RecordPattern => {
            let demand = g.port();
            for field in head.children() {
                if field.kind() == K::RecordPatternSpreadItem {
                    // §3b.3 binds the whole record, including named fields.
                    bind(
                        g,
                        names,
                        &one(&field, K::Pattern).ok()?,
                        value,
                        stage,
                        defaults,
                    )?;
                    continue;
                }
                if field.kind() != K::RecordPatternField {
                    return None;
                }
                let key = identifier(&field).ok()?;
                let item = g.port();
                let mut parts = field.children().peekable();
                let nested = parts.next_if(|n| n.kind() == K::Pattern);
                let bound = if let Some(body) = parts.next_if(|n| n.kind() == K::OperatorChain) {
                    let result = g.port();
                    let row = g.row();
                    defaults.push(Fallback {
                        scope: names.clone(),
                        body,
                        value: result,
                        effects: row,
                    });
                    g.or_else(
                        demand,
                        Field::Name(key.clone()),
                        item,
                        result,
                        Some((row, stage)),
                    )
                } else {
                    item
                };
                if parts.next().is_some() {
                    return None;
                }
                if let Some(p) = nested {
                    bind(g, names, &p, bound, stage, defaults)?;
                } else if key != "_" {
                    names.insert(key.clone(), bound);
                }
                if fields.insert(Field::Name(key), item).is_some() {
                    return None;
                }
            }
            g.product(demand, fields, false);
            g.flow(value, demand);
            return Some(());
        }
        _ => return None,
    }
    let demand = g.port();
    g.product(demand, fields, false);
    g.flow(value, demand);
    Some(())
}

impl Source<'_, '_> {
    pub(super) fn defaults(&mut self, defaults: &[Fallback]) -> Option<()> {
        for fallback in defaults {
            let mut src = Source {
                params: &fallback.scope,
                position: self.position,
                d: self.d,
                locals: self.locals,
                g: self.g,
                dots: self.dots,
                owner: self.owner,
                in_arm: self.in_arm,
                schedule: self.schedule,
            };
            let v = src.expr(&fallback.body, fallback.effects)?;
            self.g.flow(v, fallback.value);
        }
        Some(())
    }

    pub(super) fn parens(&mut self, n: &Node, now: Id) -> Option<Id> {
        if n.first_child().is_none() {
            return Some(self.g.literal(Bound::UNIT));
        }
        if !syntax::comma(n)
            && let Ok(inner) = single(n)
        {
            return self.expr(&inner, now);
        }
        let mut items = Product::new();
        for (i, field) in n.children().enumerate() {
            items.insert(Field::Index(i), self.expr(&field, now)?);
        }
        let id = self.g.port();
        self.g.product(id, items, true);
        Some(id)
    }

    pub(super) fn record(&mut self, n: &Node, now: Id) -> Option<Id> {
        let mut record = product::Record::default();
        for stmt in n
            .children()
            .filter(|s| s.kind() != K::BlockStatementSeparator)
        {
            let (key, rhs) = syntax::entry(&stmt).ok()?;
            // Evaluate every RHS, including hidden fields, in source order.
            let item = self.expr(&rhs, now)?;
            if let Some(name) = key {
                record.field(Field::Name(name), item);
            } else {
                record.extend(self.g, item)?;
            }
        }
        let id = self.g.port();
        record.finish(self.g, id)?;
        Some(id)
    }

    pub(super) fn actual(&mut self, node: &Node, now: Id) -> Option<Id> {
        if let Some(record) = syntax::argument_record(node) {
            self.record(&record, now)
        } else {
            self.expr(node, now)
        }
    }
}
