//! Source decisions already made by the checker. A single site can
//! occur at several instantiations. Retain a static target only when
//! they agree. Nothing here refers to slots or VM instructions.
use super::super::super::aliases::Aliases;
use super::super::{Data, Driver, Node, bindings, poly};
use rustc_hash::FxHashMap;

#[derive(Default)]
pub(in super::super) struct Facts {
    pub(super) erased: FxHashMap<Node, u64>,
    pub(super) calls: FxHashMap<Node, bool>,
    pub(super) buffered: FxHashMap<Node, bool>,
    pub(super) statements: FxHashMap<Node, bindings::LocalStep>,
    pub(super) selections: FxHashMap<Node, Selection>,
    pub(super) casts: FxHashMap<Node, Option<Node>>,
    pub(super) aliases: Aliases,
    pub(super) layouts:
        std::collections::HashMap<String, std::sync::Arc<super::super::attached::Layout>>,
    pub(super) shapes:
        std::collections::HashMap<String, std::rc::Rc<super::super::attached::Shape>>,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub(in super::super) enum Selection {
    Field,
    Method(Node),
    Key(String),
    Other,
    Mixed,
}

impl Facts {
    pub(in super::super) fn select(&mut self, site: &Node, selection: Selection) {
        let old = self
            .selections
            .entry(site.clone())
            .or_insert_with(|| selection.clone());
        if *old != selection {
            *old = Selection::Mixed;
        }
    }

    pub(in super::super) fn cast(&mut self, site: &Node, body: &Node) {
        let old = self
            .casts
            .entry(site.clone())
            .or_insert_with(|| Some(body.clone()));
        if old.as_ref() != Some(body) {
            *old = None;
        }
    }

    pub(in super::super) fn finish(d: &mut Driver<'_>) -> Self {
        let mut facts = *d.cps.take().expect("checked source inspection");
        for f in d.globals.names.values().filter_map(Data::row_definition) {
            if let Some(scheme) = &f.scheme
                && scheme.args.len() <= 64
            {
                let mut erased = 0;
                for (i, arg) in scheme.args.iter().enumerate() {
                    if arg.live().is_none()
                        && !matches!(scheme.result,poly::Slot::Variable(j) if j==i)
                    {
                        erased |= 1u64 << i;
                    }
                }
                facts.erased.insert(f.body.clone(), erased);
            }
        }
        facts.calls = std::mem::take(&mut d.call_plans);
        facts.buffered = std::mem::take(&mut d.buffered_plans);
        facts.statements = std::mem::take(&mut d.statements);
        facts.aliases = d.types.aliases.clone();
        facts.layouts = std::mem::take(&mut d.attached.layouts);
        facts.shapes = std::mem::take(&mut d.shapes);
        facts
    }
}
