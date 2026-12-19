//! Selection results belong to the occurrence, not to a single name in
//! the symbol table. The same member can have different types on two
//! receivers, even inside one expression.
use super::*;
use std::cell::RefCell;

#[derive(Debug, Serialize)]
pub struct Member {
    pub name: String,
    pub ty: String,
    pub field: bool,
}

pub(in super::super) enum Members {
    Inspect {
        root: Node,
        types: RefCell<HashMap<(usize, usize), String>>,
    },
    Argument {
        site: Node,
        choices: Vec<String>,
        fitting: RefCell<HashMap<String, String>>,
    },
    Complete {
        field: Node,
        prefix: String,
        matches: RefCell<Vec<Member>>,
    },
}

impl Members {
    pub(super) fn inspect(root: &Node) -> Self {
        Self::Inspect {
            root: root.clone(),
            types: RefCell::default(),
        }
    }

    pub(in super::super) fn targets_manuscript(&self, doc: &Node) -> bool {
        match self {
            Self::Inspect { .. } => false,
            Self::Complete { field: site, .. } | Self::Argument { site, .. } => {
                site.ancestors().any(|parent| &parent == doc)
            }
        }
    }

    pub(in super::super) fn member_pattern(body: &Node) -> Option<Node> {
        body.parent()?
            .prev_sibling()?
            .first_child()?
            .children()
            .find(|n| n.kind() == K::PatternFieldTail)
    }

    // A companion declaration owns the full arrow including the receiver.
    // Uses above retain just the selected type, which can be specialized.
    pub(in super::super) fn declarations(&self, d: &Driver<'_>) {
        let Self::Inspect { types, .. } = self else {
            return;
        };
        let Some(scope) = d.link else { return };
        for definition in d.methods.values() {
            let Some(signature) = definition.inferred.get() else {
                continue;
            };
            let Some(member) = Self::member_pattern(&definition.body) else {
                continue;
            };
            if let Some(site) = self.location(scope, &member) {
                types.borrow_mut().insert(site, signature.to_string());
            }
        }
    }

    pub(super) fn publish(self, analysis: &mut Analysis) {
        if let Self::Inspect { types, .. } = self {
            for ((file, start), ty) in types.into_inner() {
                analysis.files[file].selections.insert(start, ty);
            }
        }
    }

    pub(in super::super) fn location(&self, link: &Link, field: &Node) -> Option<(usize, usize)> {
        let Self::Inspect { root, .. } = self else {
            return None;
        };
        let id = if field.ancestors().last().as_ref() == Some(root) {
            0
        } else {
            link.source_of(field)??;
            link.source_id(field)
        };
        let token = tokens(field).find(|t| t.kind() == K::Identifier)?;
        Some((id, usize::from(token.text_range().start())))
    }
}
