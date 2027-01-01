//! Selection results belong to the occurrence, not to a single name in
//! the symbol table. The same member can have different types on two
//! receivers, even inside one expression.
use super::*;
use std::cell::{Cell, RefCell};

#[derive(Debug, Serialize)]
pub struct Member {
    pub name: String,
    pub ty: String,
    pub field: bool,
}

#[derive(Clone)]
pub(in super::super) struct Selected {
    pub ty: String,
    pub kind: &'static str,
}

pub(in super::super) enum Members {
    Inspect {
        root: Node,
        // A failed solve can still have published a local type.
        // Retrying it must reproduce that write, even on replacement.
        observed: Cell<bool>,
        types: RefCell<HashMap<(usize, usize), Selected>>,
        locals: RefCell<HashMap<(usize, usize), String>>,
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
            observed: Cell::new(false),
            types: RefCell::default(),
            locals: RefCell::default(),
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

    pub(in super::super) fn binding_pattern(body: &Node) -> Option<Node> {
        let header = body.parent()?.prev_sibling()?;
        (header.kind() == K::BindingHeader).then(|| header.first_child())?
    }

    pub(in super::super) fn member_pattern(body: &Node) -> Option<Node> {
        Self::binding_pattern(body)?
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
                types.borrow_mut().insert(
                    site,
                    Selected {
                        ty: signature.to_string(),
                        kind: "method",
                    },
                );
            }
        }
    }

    pub(super) fn publish(self, analysis: &mut Analysis) {
        if let Self::Inspect { types, locals, .. } = self {
            for ((file, start), ty) in locals.into_inner() {
                if let Some(token) = analysis.files[file].token_at(start)
                    && token.declaration
                    && let Some(id) = token.symbol
                    && analysis.symbols[id].local
                {
                    analysis.symbols[id].ty.get_or_insert(ty);
                }
            }
            for ((file, start), selected) in types.into_inner() {
                let file = &mut analysis.files[file];
                if let Ok(i) = file.tokens.binary_search_by_key(&start, |t| t.range.start) {
                    file.tokens[i].kind = selected.kind;
                }
                file.selections.insert(start, selected.ty);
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
        let token =
            tokens(field).find(|t| matches!(t.kind(), K::Identifier | K::SigilIdentifier))?;
        Some((id, usize::from(token.text_range().start())))
    }
}
