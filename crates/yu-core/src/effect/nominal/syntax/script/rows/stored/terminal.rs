//! WeakTail. All declarations precede this final run of expressions.
//! Check their uses once, before emitting any of them, if a weak
//! dictionary needs the result. Never speculate across a binding.
use super::*;

type Selected = Rc<HashMap<usize, Base>>;
pub(super) type Selections = HashMap<*const Scheme, Selected>;
type Demand = (Id, Option<Selector>, Id);
type Table = HashMap<(u64, Id), Option<Base>>;

pub(super) struct Solved {
    count: usize,
    wanted: HashSet<*const Scheme>,
    slots: Selections,
}

impl Solved {
    pub(super) fn unchanged(&self, n: usize, wanted: &HashSet<*const Scheme>) -> bool {
        self.count == n && self.wanted == *wanted
    }

    pub(super) fn agrees(&self, other: &Selections) -> bool {
        &self.slots == other
    }

    // WeakTail.loaded, untouched, routed. The module-wide choice
    // wins only at that dictionary slot in that original binding.
    pub(super) fn apply(&self, s: &Arc<Scheme>, earlier: Option<Selected>) -> Option<Selected> {
        let Some(keys) = self.slots.get(&Arc::as_ptr(s)) else {
            return earlier;
        };
        let Some(mut merged) = earlier else {
            return Some(keys.clone());
        };
        Rc::make_mut(&mut merged).extend(keys.iter().map(|(&i, &b)| (i, b)));
        Some(merged)
    }
}

pub(super) fn publish(out: &mut Selections, s: *const Scheme, needs: &[Demand], table: &Table) {
    let mut selected = HashMap::new();
    for (slot, (_, query, item)) in needs.iter().enumerate() {
        if let Some(role) = query.as_ref().and_then(Selector::unary)
            && let Some(&Some(base)) = table.get(&(role.id, *item))
        {
            selected.insert(slot, base);
        }
    }
    #[cfg(test)]
    observe(needs, table, &selected);
    if !selected.is_empty() {
        out.insert(s, Rc::new(selected));
    }
}

impl Store {
    pub(in super::super::super) fn inspection(items: &[Node]) -> Inspection {
        let first = items
            .iter()
            .rposition(|n| {
                !matches!(
                    n.kind(),
                    K::OperatorChain | K::ForStatement | K::PostfixIfExpression
                )
            })
            .map_or(0, |i| i + 1);
        Inspection {
            first,
            until: 0,
            error: None,
        }
    }

    fn needs_dictionary(&self) -> bool {
        self.uses.iter().any(|s| {
            s.stored.is_some()
                && s.elements.iter().any(|e| {
                    e.key
                        .as_ref()
                        .and_then(|k| k.declaration.as_deref())
                        .is_some_and(|r| r.unary.is_some())
                })
        })
    }
}

pub(in super::super::super) struct Inspection {
    first: usize,
    until: usize,
    error: Option<Box<Diagnostic>>,
}

impl Inspection {
    pub(in super::super::super) fn check(
        &mut self,
        d: &mut Driver<'_>,
        items: &[Node],
        i: usize,
        exports: &[(String, exports::Export<'_>)],
        mut revision: Option<&mut Revision<'_>>,
    ) -> Check<()> {
        if i < self.until {
            return Ok(());
        }
        if let Some(e) = self.error.take() {
            return Err(*e);
        }
        let mut inspect = |d: &mut Driver<'_>, j: usize| match revision.as_deref_mut() {
            Some(rev) => rev.check_root(d, &items[j], j),
            None => d.check_root(&items[j], Some(j)),
        };
        inspect(d, i)?;
        if i != self.first || !d.stored.needs_dictionary() {
            return Ok(());
        }
        // WeakTail.checks, order. Delay a later check error until all
        // earlier expressions have been emitted (or failed in order).
        self.until = items.len();
        for j in i + 1..items.len() {
            if let Err(e) = inspect(d, j) {
                self.until = j;
                self.error = Some(Box::new(e));
                break;
            }
        }
        let wanted = exports
            .iter()
            .filter_map(|(_, key)| {
                match key {
                    exports::Export::Global(k) => {
                        d.linked_value(k).and_then(|v| d.stored.original(k, v))
                    }
                    exports::Export::Method(f) => f.inferred.get(),
                }
                .map(Arc::as_ptr)
            })
            .collect();
        let mut slots = Selections::default();
        if d.stored
            .solve(
                &items[i],
                &wanted,
                &d.attached,
                &d.effects.catalog,
                Some(&mut slots),
            )
            .is_ok()
        {
            d.stored.terminal = Some(Box::new(Solved {
                count: d.stored.uses.len(),
                wanted,
                slots,
            }));
        }
        Ok(())
    }
}

// WeakTail.check. Observe the pre-solve request order and the graph's
// committed role/output choices separately from the sparse slot vector.
#[cfg(test)]
fn observe(needs: &[Demand], table: &Table, selected: &HashMap<usize, Base>) {
    attached::output_replay::observe(|log| {
        let owners = needs
            .iter()
            .map(|(_, q, i)| {
                q.as_ref()
                    .and_then(Selector::unary)
                    .map_or_else(|| "none".to_owned(), |r| format!("some ({},{i})", r.id))
            })
            .collect::<Vec<_>>()
            .join(",");
        let mut pairs: Vec<_> = table.iter().filter_map(|(&k, &b)| Some((k, b?))).collect();
        pairs.sort_unstable_by_key(|e| e.0);
        let entries = pairs
            .into_iter()
            .map(|((r, i), b)| format!("(({r},{i}),.{})", b.name()))
            .collect::<Vec<_>>()
            .join(",");
        let check =
            format!("Yulang.UnifiedInference.SccProjection.WeakTail.check [{owners}] [{entries}]");
        let mut actual = (0..needs.len())
            .map(|slot| {
                selected
                    .get(&slot)
                    .map_or_else(|| "none".to_string(), |b| format!("some .{}", b.name()))
            })
            .collect::<Vec<_>>();
        log.insert(format!("{check} [{}] = true", actual.join(",")));
        if let Some(i) = actual.iter().position(|v| v != "none") {
            let mut missing = actual.clone();
            missing[i] = "none".into();
            log.insert(format!("{check} [{}] = false", missing.join(",")));
            if let Some(j) = actual.iter().position(|v| v != "none" && v != &actual[i]) {
                log.cover("distinct weak terminal slots", true);
                actual.swap(i, j);
                log.insert(format!("{check} [{}] = false", actual.join(",")));
            }
        }
    });
}
