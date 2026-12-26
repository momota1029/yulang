//! Inputs to an ordinary function declaration, before row inference.
//! The item itself owns every offset. Do not retain its old parent or any
//! inferred scheme, recursive library slot, or other per-image state.
use super::{Data, Definition, Driver, K, Node, Param, ParameterShape, Rc};
use arrayvec::ArrayVec;
use rowan::{GreenNode, TextRange, TextSize};

pub(in super::super) struct Declaration {
    syntax: GreenNode,
    name: Box<str>,
    recursive: bool,
    params: ArrayVec<Option<TextSize>, 4>,
    reads: ArrayVec<TextSize, 4>,
}

impl Declaration {
    pub(in super::super) fn record(item: &Node, name: &str, value: &Data) -> Option<Self> {
        let Data::Function(f) = value else {
            return None;
        };
        if !f.module_binding
            || f.scheme.is_some()
            || f.receiver.is_some()
            || f.local_loop.is_some()
            || f.result.is_some()
            || f.scalar_duplicate.is_some()
            || f.has_qualified_reads
            || !f.clauses.is_empty()
            || name == "_"
        {
            return None;
        }
        // Each reopened occurrence descends from the item root. Bound the
        // number of paths so deep, many-read bodies keep the linear walker.
        let mut params = ArrayVec::new();
        let mut reads = ArrayVec::new();
        if f.references.len() > reads.capacity() || f.params.len() > params.capacity() {
            return None;
        }
        let range = item.text_range();
        let relative = |site: TextRange| {
            (range.contains_range(site) && !site.is_empty()).then(|| site.start() - range.start())
        };
        for p in &f.params {
            params.push(match p {
                Param::Unit => None,
                Param::Pattern {
                    node,
                    effective: ParameterShape::Direct,
                    optional_record: false,
                    computation: false,
                    ..
                } if node.kind() == K::Pattern => Some(relative(node.text_range())?),
                _ => return None,
            });
        }
        for token in &f.references {
            reads.push(relative(token.text_range())?);
        }
        Some(Self {
            syntax: item.green().into_owned(),
            name: name.into(),
            recursive: f.recursive.get(),
            params,
            reads,
        })
    }

    pub(in super::super) fn matches(&self, item: &Node) -> bool {
        std::ptr::eq(&*self.syntax, item.green().as_ref())
    }

    pub(in super::super) fn name(&self) -> &str {
        &self.name
    }

    // Caller has checked the flat grammar and the identity of the item.
    pub(in super::super) fn open(
        &self,
        d: &Driver<'_>,
        position: usize,
        item: &Node,
    ) -> Option<(String, Data)> {
        debug_assert!(self.matches(item));
        let base = item.text_range().start();
        let at = |offset: TextSize| item.covering_element(TextRange::at(base + offset, 1.into()));
        let body = item.last_child()?.first_child()?;
        let mut params = Vec::with_capacity(self.params.len());
        for &offset in &self.params {
            let Some(offset) = offset else {
                params.push(Param::Unit);
                continue;
            };
            let node = at(offset).ancestors().find(|n| n.kind() == K::Pattern)?;
            if node.text_range().start() != base + offset {
                return None;
            }
            params.push(Param::Pattern {
                node,
                effective: ParameterShape::Direct,
                optional_record: false,
                computation: false,
                binds_only: Default::default(),
            });
        }
        let mut references = Vec::with_capacity(self.reads.len());
        for &offset in &self.reads {
            references.push(at(offset).into_token()?);
        }
        let f = Definition {
            inferred: Default::default(),
            lifted: Default::default(),
            scheme: None,
            scalar_duplicate: None,
            recursive: std::cell::Cell::new(self.recursive),
            references,
            has_qualified_reads: false,
            position: Some(position),
            entry: d.library.compiled_symbol(&self.name, &body),
            module_binding: true,
            params,
            clauses: Vec::new(),
            body,
            receiver: None,
            result: None,
            local_loop: None,
        };
        Some((self.name.to_string(), Data::Function(Rc::new(f))))
    }
}
