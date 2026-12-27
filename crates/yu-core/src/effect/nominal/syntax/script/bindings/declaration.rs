//! Inputs to an ordinary function declaration, before row inference.
//! The item itself owns every offset. Do not retain its old parent or any
//! inferred scheme, recursive library slot, or other per-image state.
use super::{Data, Definition, Driver, K, Node, Param, ParameterShape, Rc};
use arrayvec::ArrayVec;
use rowan::{GreenNode, TextRange, TextSize};

mod sites;
pub(super) use sites::Sites;

pub(in super::super) struct Declaration {
    syntax: GreenNode,
    name: Box<str>,
    recursive: bool,
    pub(in super::super) public: bool,
    params: ArrayVec<Option<TextSize>, 4>,
    reads: ArrayVec<TextSize, 4>,
}

impl Declaration {
    pub(in super::super) fn record(
        item: &Node,
        name: &str,
        value: &Data,
        public: bool,
    ) -> Option<Self> {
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
            public,
            params,
            reads,
        })
    }

    pub(in super::super) fn matches(&self, item: &Node) -> bool {
        self.matches_green(&item.green())
    }

    pub(in super::super) fn matches_green(&self, item: &rowan::GreenNodeData) -> bool {
        std::ptr::eq(&*self.syntax, item)
    }

    pub(in super::super) fn name(&self) -> &str {
        &self.name
    }

    // Caller has checked the flat grammar and the identity of the item.
    pub(in super::super) fn open(
        self: &Rc<Self>,
        d: &Driver<'_>,
        position: usize,
        item: &Node,
    ) -> Option<(String, Data)> {
        debug_assert!(self.matches(item));
        let (body, entry) = d.library.declaration_body(&self.name, item)?;
        let f = self.definition(position, item, body, entry);
        Some((self.name.to_string(), Data::Function(f)))
    }

    pub(in super::super) fn definition(
        self: &Rc<Self>,
        position: usize,
        item: &Node,
        body: Node,
        entry: Option<usize>,
    ) -> Rc<Definition> {
        Rc::new(Definition {
            inferred: Default::default(),
            lifted: Default::default(),
            scheme: None,
            scalar_duplicate: None,
            recursive: std::cell::Cell::new(self.recursive),
            references: Sites::deferred(self, item),
            has_qualified_reads: false,
            position: Some(position),
            entry,
            module_binding: true,
            params: Sites::deferred(self, item),
            clauses: Vec::new(),
            body,
            receiver: None,
            result: None,
            local_loop: None,
        })
    }
}
