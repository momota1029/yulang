//! Shared ordered requirements of a generalized scheme. A sparse patch
//! always refers to an original vector, never to the last patch. Reading
//! all requests (for display or instantiation) remains linear.
use super::*;

#[derive(Debug)]
pub(super) enum Requirements {
    All(Vec<Element>),
    Edited(Box<Edits>),
}

#[derive(Debug)]
pub(super) struct Edits {
    original: Arc<Scheme>,
    changed: Vec<(usize, Element)>,
}

impl Requirements {
    fn parts(&self) -> (&[Element], &[(usize, Element)]) {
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
                replacement
            } else {
                e
            }
        })
    }

    // Called only for a checked flat quote. slots[i] is the scalar
    // key of demand i, never the output variable of that demand.
    pub(super) fn rekey(previous: &Arc<Scheme>, slots: &[Base]) -> Option<Arc<Scheme>> {
        let original = match &previous.elements {
            Self::All(_) => previous,
            Self::Edited(e) => &e.original,
        };
        let Self::All(all) = &original.elements else {
            return None;
        };
        let mut changed = Vec::new();
        for (i, (d, &base)) in all.get(..slots.len())?.iter().zip(slots).enumerate() {
            let k = d.key.as_ref()?;
            let lower = Bound::scalar(base);
            if lower != k.lower {
                let key = IndexKey {
                    declaration: k.declaration.clone(),
                    rows: k.rows.clone(),
                    lower,
                    ..IndexKey::default()
                };
                changed.push((
                    i,
                    Element {
                        inputs: d.inputs.clone(),
                        receiver: None,
                        key: Some(key),
                        item: d.item,
                        upper: None,
                    },
                ));
            }
        }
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
// computation grants, and nested row structures before caching this scheme.
impl Scheme {
    fn with_requirements(&self, elements: Requirements) -> Option<Self> {
        let Ty::Arrow(arg, row, result) = &self.ty else {
            return None;
        };
        let ty = Ty::Arrow(
            arg.clone(),
            ArrowRows {
                result: row.result.clone(),
                repeated: row.repeated.clone(),
                last: row.last,
                replay: None,
                arguments: Box::default(),
                named_input: false,
                families: Box::default(),
                packets: Box::default(),
                suffixes: Box::default(),
            },
            result.clone(),
        );
        Some(Self {
            ty,
            elements,
            demands: Box::default(),
            error_lifts: Box::default(),
            pure_rows: Vec::new(),
            callback_sources: Box::default(),
            fresh_callbacks: Box::default(),
            stored: None,
            captures: None,
            displays: Vec::new(),
            arithmetic: Vec::new(),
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
