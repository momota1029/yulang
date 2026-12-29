//! §7.4. A shared name denotes the union of the replies at that slot.
//! Only the printer shares names. Reopening the scheme keeps each reply.
use super::*;

impl Scheme {
    pub(super) fn observe_scheme(&self, names: &mut Names) {
        // An unconditional contribution to an empty upper bound
        // is itself empty. A filtered or conditional one need not be.
        for atom in self
            .pure_rows
            .iter()
            .filter(|row| row.stored.as_ref().is_none_or(|keys| keys.is_empty()))
            .flat_map(|row| &row.actual)
        {
            if let Atom::Return(id, _, removed, None) = atom
                && removed.is_empty()
            {
                names.pure.insert(*id);
            }
        }
        names.observe(&self.ty);
        if !names.multiple_replies
            || names.weak
            || self.has_origins
            || !names.aliases.is_empty()
            || !self.displays.is_empty()
            || !self.arithmetic.is_empty()
            || !self.elements.is_empty()
        {
            return;
        }
        let mut uses = Uses::default();
        uses.visit(&self.ty);
        let mut first = HashMap::new();
        for id in uses.replies {
            let sites = &uses.positions[&id];
            if let Some(&other) = first.get(sites) {
                names.aliases.insert(id, other);
            } else {
                first.insert(sites, id);
            }
        }
    }
}

impl Exchange<Ty> {
    pub(super) fn free_reply(&self) -> Option<(usize, Id)> {
        if self.action.is_none()
            && !self.consumed
            && self.payload.is_none()
            && let Some((slot, Ty::Input(id, None))) = &self.reply
        {
            Some((*slot, *id))
        } else {
            None
        }
    }
}

#[derive(Default)]
struct Uses {
    next: usize,
    replies: std::collections::BTreeSet<Id>,
    positions: HashMap<Id, Vec<usize>>,
}

impl Uses {
    fn position(&mut self, ids: &[Id]) {
        self.next += 1;
        for &id in ids {
            self.positions.entry(id).or_default().push(self.next);
        }
    }

    fn visit(&mut self, ty: &Ty) {
        match ty {
            Ty::Arrow(a, row, b) => {
                self.visit(a);
                // Keep different operations distinct even when both
                // contribute to one parent in the printed row.
                let mut slots = HashMap::<_, Vec<Id>>::new();
                for s in &row.families {
                    if let Some((slot, id)) = s.free_reply() {
                        self.replies.insert(id);
                        slots.entry((s.key, slot)).or_default().push(id);
                    } else {
                        for (_, t) in s.payload.iter().chain(&s.reply) {
                            self.visit(t);
                        }
                    }
                }
                for ids in slots.values_mut() {
                    ids.sort_unstable();
                    ids.dedup();
                    self.position(ids);
                }
                self.visit(b);
            }
            Ty::Output(ids, _) => self.position(ids),
            Ty::Input(id, _) => self.position(&[*id]),
            Ty::List(center, item, _, _) => {
                self.position(&[*center]);
                self.visit(item);
            }
            Ty::Top | Ty::Packed(_) => (),
            Ty::Enum(_, item) => self.visit(item),
            Ty::Union(parts) => {
                for part in parts {
                    self.visit(part);
                }
            }
            Ty::Product(fields, _) => {
                for field in fields.values() {
                    self.visit(field);
                }
            }
        }
    }
}
