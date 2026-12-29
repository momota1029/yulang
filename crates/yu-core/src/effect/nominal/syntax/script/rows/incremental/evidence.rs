//! Only premise-free, ground answers can leave their selection wave.
//! Import checks the current unique dictionary, including every row slot.
//! Runtime method bodies and selection errors are never cached.
use super::*;
use attached::{
    Column, Output,
    evidence::{Answer, InputKey, ValueOf},
};
use std::cell::RefCell;

type Key = (usize, u64, InputKey);

#[derive(Default)]
pub(in super::super::super) struct Evidence {
    answers: RefCell<HashMap<Key, Answer<Id>>>,
    imported: RefCell<HashMap<Key, Answer<Id>>>,
}

impl Evidence {
    pub(super) fn import(&self, old: &Self, catalog: &attached::Catalog) {
        let mut entries = self.imported.borrow_mut();
        for (&(owner, role, key), answer) in old.answers.borrow().iter() {
            let Some((_, layout)) = catalog.layout_by_id(owner) else {
                continue;
            };
            let Ok(rule) = layout.dictionary(role, key) else {
                continue;
            };
            let output = match answer.value {
                Some(ValueOf::Fixed(b)) => Some(Output::Direct(Column::Fixed(b))),
                Some(ValueOf::Nominal(id)) => Some(Output::Nominal(id)),
                Some(ValueOf::Sequence(kind, base)) => Some(Output::Sequence(kind, base)),
                Some(ValueOf::Input(_)) => continue,
                None => None,
            };
            if layout.arity == 0
                && rule.needs.is_empty()
                && rule.output == output
                && rule.rows == answer.rows
            {
                entries.insert((owner, role, key), answer.clone());
            }
        }
    }
    pub(in super::super) fn get(
        &self,
        owner: usize,
        role: u64,
        key: InputKey,
    ) -> Option<Answer<Id>> {
        let k = (owner, role, key);
        if let Some(value) = self.answers.borrow().get(&k) {
            return Some(value.clone());
        }
        let value = self.imported.borrow().get(&k)?.clone();
        self.answers.borrow_mut().insert(k, value.clone());
        Some(value)
    }

    pub(super) fn finish(&self) -> usize {
        let used = self.answers.borrow();
        self.imported
            .take()
            .keys()
            .filter(|k| used.contains_key(k))
            .count()
    }
    pub(in super::super) fn insert(
        &self,
        owner: usize,
        role: u64,
        key: InputKey,
        answer: &Answer<Id>,
    ) {
        if !matches!(key, InputKey::Rigid(_))
            && !matches!(answer.value, Some(ValueOf::Input(_)))
            && answer.height == 0
        {
            self.answers
                .borrow_mut()
                .insert((owner, role, key), answer.clone());
        }
    }
}
