//! Shared ordered requirements of a generalized scheme. A sparse patch
//! always refers to an original vector, never to the last patch. Reading
//! all requests (for display or instantiation) remains linear.
use super::*;

#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Debug)]
pub(super) enum Requirements {
    All(Vec<Element>),
    Edited(Box<Edits>),
}

#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Debug)]
pub(super) struct Edits {
    original: Arc<Scheme>,
    changed: Vec<(usize, Arc<Element>)>,
}

impl Requirements {
    fn parts(&self) -> (&[Element], &[(usize, Arc<Element>)]) {
        match self {
            Self::All(v) => (v, &[]),
            Self::Edited(e) => {
                let Self::All(v) = &e.original.elements else {
                    unreachable!()
                };
                (v, &e.changed)
            }
        }
    }

    pub(super) fn len(&self) -> usize {
        self.parts().0.len()
    }

    pub(super) fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub(super) fn iter(&self) -> impl ExactSizeIterator<Item = &Element> {
        let (all, mut changes) = self.parts();
        all.iter().enumerate().map(move |(i, e)| {
            if let Some(((j, replacement), tail)) = changes.split_first()
                && i == *j
            {
                changes = tail;
                replacement.as_ref()
            } else {
                e
            }
        })
    }

    // Called only for a checked flat quote. slots[i] is the scalar
    // key of demand i, never the output variable of that demand.
    pub(super) fn rekey(previous: &Arc<Scheme>, slots: &[Base]) -> Option<Arc<Scheme>> {
        let original = Self::original(previous);
        let (all, _) = original.elements.parts();
        let mut changed = Vec::new();
        for (i, (d, &base)) in all.get(..slots.len())?.iter().zip(slots).enumerate() {
            let lower = Bound::scalar(base);
            if lower != d.key.as_ref()?.lower {
                changed.push((i, Self::replacement(d, lower)?));
            }
        }
        Self::patch(original, changed)
    }

    fn original(s: &Arc<Scheme>) -> &Arc<Scheme> {
        match &s.elements {
            Self::All(_) => s,
            Self::Edited(e) => &e.original,
        }
    }

    fn replacement(d: &Element, lower: Bound) -> Option<Arc<Element>> {
        let k = d.key.as_ref()?;
        Some(Arc::new(Element {
            inputs: d.inputs.clone(),
            lower: d.lower,
            receiver: None,
            key: Some(IndexKey {
                declaration: k.declaration.clone(),
                rows: k.rows.clone(),
                lower,
                ..IndexKey::default()
            }),
            item: d.item,
            upper: None,
        }))
    }

    // Copy only the sparse overlay. Returning to an original key deletes
    // that entry. The row ports and the immutable arrow remain shared.
    pub(super) fn rekey_at(
        previous: &Arc<Scheme>,
        i: usize,
        base: Base,
    ) -> Option<(Arc<Scheme>, usize)> {
        let (all, edits) = previous.elements.parts();
        let d = all.get(i)?;
        let lower = Bound::scalar(base);
        let pos = edits.binary_search_by_key(&i, |(j, _)| *j);
        let current = pos.map_or(d, |j| edits[j].1.as_ref());
        if current.key.as_ref()?.lower == lower {
            return Some((previous.clone(), 0));
        }
        let mut next = edits.to_vec();
        match pos {
            Ok(j) if d.key.as_ref()?.lower == lower => {
                next.remove(j);
            }
            Ok(j) => next[j].1 = Self::replacement(d, lower)?,
            Err(j) => next.insert(j, (i, Self::replacement(d, lower)?)),
        }
        Some((Self::patch(Self::original(previous), next)?, 1))
    }

    fn patch(original: &Arc<Scheme>, changed: Vec<(usize, Arc<Element>)>) -> Option<Arc<Scheme>> {
        if changed.is_empty() {
            return Some(original.clone());
        }
        let elements = Self::Edited(Box::new(Edits {
            original: original.clone(),
            changed,
        }));
        Some(Arc::new(original.with_requirements(elements)?))
    }
}

// Interface::read certified the absence of captures, origins, templates,
// declared record views, computation grants, and nested row structures.
impl Scheme {
    fn with_requirements(&self, elements: Requirements) -> Option<Self> {
        let Ty::Arrow(arg, row, result) = &self.ty else {
            return None;
        };
        let ty = Ty::Arrow(arg.clone(), row.clone(), result.clone());
        Some(Self {
            program: Default::default(),
            higher: self.higher.clone(),
            constructor_demands: self.constructor_demands.clone(),
            result_requirements: self.result_requirements.clone(),
            ty,
            value_record_presence: None,
            elements,
            demands: Box::default(),
            error_lifts: Box::default(),
            live_variables: false,
            pure_rows: Vec::new(),
            callback_sources: Box::default(),
            fresh_callbacks: Box::default(),
            scalar_bindings: Box::default(),
            stored: None,
            captures: None,
            weak_names: Box::default(),
            displays: Vec::new(),
            arithmetic: Vec::new(),
            orders: self.orders.clone(),
            dispatch: self.dispatch.clone(),
            forwarding: self.forwarding.clone(),
            saved: self.saved.clone(),
            has_origins: false,
            template: None,
            #[cfg(test)]
            collector_report: None,
            #[cfg(test)]
            guard_report: None,
            #[cfg(test)]
            fold_report: None,
            #[cfg(test)]
            index_report: None,
            #[cfg(test)]
            loop_report: None,
            #[cfg(test)]
            state_report: None,
            #[cfg(test)]
            reply_report: None,
            #[cfg(test)]
            exchange_report: None,
            #[cfg(test)]
            local_report: None,
            #[cfg(test)]
            family_report: None,
            #[cfg(test)]
            multiplicity_report: None,
            #[cfg(test)]
            guard_syntax: None,
            #[cfg(test)]
            callback_state: None,
            #[cfg(test)]
            transfers: None,
            #[cfg(test)]
            context_report: None,
            #[cfg(test)]
            sequence: None,
            #[cfg(test)]
            shared_report: None,
            #[cfg(test)]
            branches_report: None,
            #[cfg(test)]
            dictionary_report: None,
            #[cfg(test)]
            arithmetic_report: None,
        })
    }
}
