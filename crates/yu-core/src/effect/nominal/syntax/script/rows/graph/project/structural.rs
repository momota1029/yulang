//! Signed value and row readback. Capture the actual recursive returns, before
//! an enclosing list can clear its child's variables or a union can
//! merge two nominal arguments.
mod arrow;
mod family;
use super::*;
use routes::observations::scc::lower;
use std::cell::RefCell;
use std::collections::BTreeSet;

#[derive(Default)]
pub(super) struct Recorder(RefCell<Option<Sample>>);

struct Sample {
    depth: usize,
    symbols: Symbols,
    scalars: BTreeSet<String>,
    rows: BTreeSet<String>,
    results: Vec<String>,
}

impl Recorder {
    pub(super) fn enter(&self, g: &Graph) {
        if g.replay.as_ref().is_some_and(|r| r.scalar_reads.is_some()) {
            let mut current = self.0.borrow_mut();
            let sample = current.get_or_insert_with(|| Sample {
                depth: 0,
                symbols: Symbols::new(g),
                scalars: BTreeSet::new(),
                rows: BTreeSet::new(),
                results: Vec::new(),
            });
            sample.depth += 1;
        }
    }

    pub(super) fn scalar(&self, query: String) {
        if let Some(sample) = self.0.borrow_mut().as_mut() {
            sample.scalars.insert(query);
        }
    }

    pub(super) fn row(&self, query: String) {
        if let Some(sample) = self.0.borrow_mut().as_mut() {
            sample.rows.insert(query);
        }
    }

    pub(super) fn returned(&self, env: &Boundary, g: &Graph, i: Id, pos: bool, ty: &Ty) {
        let mut current = self.0.borrow_mut();
        let Some(sample) = current.as_mut() else {
            return;
        };
        let result = sample.symbols.ty(ty);
        sample.results.push(format!("(({i},{pos}),{result})"));
        sample.depth -= 1;
        if sample.depth == 0 {
            let sample = current.take().unwrap();
            let view = sample.symbols.view(g, env);
            let scalars = sample.scalars.into_iter().collect::<Vec<_>>().join(",");
            let rows = sample.rows.into_iter().collect::<Vec<_>>().join(",");
            let results = sample.results.join(",");
            let pass = g.replay.as_ref().unwrap().scalar_reads.as_ref().unwrap();
            pass.structural(g, view, format!("⟨[{scalars}],[{rows}],[{results}]⟩"));
        }
    }
}

// All IDs in a call tree refer to one table. Register solved heads
// before any result, so an unexpected returned head has a fresh ID.
struct Symbols {
    fields: HashMap<Field, Id>,
    indexed: Vec<Id>,
    heads: Vec<Head>,
    blocks: HashMap<(Id, String), Id>,
    names: HashMap<String, Id>,
}

impl Symbols {
    fn new(g: &Graph) -> Self {
        let keys: BTreeSet<_> = g
            .products
            .values()
            .flat_map(|fields| fields.keys())
            .chain(g.required.values().flat_map(|keys| keys.iter()))
            .chain(g.optional.values().flatten())
            .chain(g.spreads.values().flat_map(|s| &s.fixed))
            .collect();
        let mut symbols = Self {
            fields: HashMap::new(),
            indexed: Vec::new(),
            heads: Vec::new(),
            blocks: HashMap::new(),
            names: HashMap::new(),
        };
        for (i, key) in keys.into_iter().enumerate() {
            symbols.fields.insert(key.clone(), i);
            if matches!(key, Field::Index(_)) {
                symbols.indexed.push(i);
            }
        }
        for i in 0..g.ports.len() {
            if let Some((head, _)) = g.variants.get(&i) {
                symbols.head(head);
            }
        }
        symbols
    }

    fn head(&mut self, h: &Head) -> (usize, usize, usize) {
        let slot = self
            .heads
            .iter()
            .position(|k| {
                k.owner == h.owner
                    && k.name == h.name
                    && match (&k.layout, &h.layout) {
                        (Some(a), Some(b)) => Arc::ptr_eq(a, b),
                        (None, None) => true,
                        _ => false,
                    }
            })
            .unwrap_or_else(|| {
                self.heads.push(h.clone());
                self.heads.len() - 1
            });
        match h.owner {
            Nominal::Enum(owner) => (1, owner, slot),
            Nominal::MultiEnum(owner) => (2, owner, slot),
            _ => (0, slot, slot),
        }
    }

    fn block(&mut self, t: &Packed) -> Id {
        let head = self.head(t.head()).2;
        let next = self.blocks.len();
        *self.blocks.entry((head, t.text())).or_insert(next)
    }

    fn keys<'a>(&self, keys: impl Iterator<Item = &'a Field>) -> Vec<Id> {
        keys.map(|k| self.fields[k]).collect()
    }

    fn view(mut self, g: &Graph, env: &Boundary) -> String {
        let n = g.ports.len();
        let mut arrows = Vec::new();
        let mut products = Vec::new();
        let mut required = Vec::new();
        let mut optional = Vec::new();
        let mut lists = Vec::new();
        let mut variants = Vec::new();
        let mut upper = Vec::new();
        let mut names = Vec::new();
        let mut heads = Vec::new();
        let mut packed = Vec::new();
        let mut shared = Vec::new();
        let mut opened = Vec::new();
        let mut spreads = Vec::new();
        let mut origins = Vec::new();
        let mut provided = Vec::new();
        let mut alternatives = Vec::new();
        for (i, p) in g.ports.iter().enumerate() {
            if let Some(a) = p.arrow_in(i, &g.arrows, &g.wide_arrows) {
                arrows.push((i, a.input, a.output, a.latent));
            }
            if let Some(fs) = g.products.get(&i) {
                let fields: Vec<_> = fs.iter().map(|(f, &j)| (self.fields[f], j)).collect();
                products.push((i, fields));
                if let Some(j) = env.shared.record_source(g, i) {
                    shared.push((i, j));
                }
            }
            if let Some(fs) = g.required.get(&i) {
                let mut ids = self.keys(fs.iter());
                ids.sort_unstable();
                required.push((i, ids));
            }
            if let Some(fs) = g.optional.get(&i) {
                optional.push((i, self.keys(fs.iter())));
            }
            if let Some(j) = g.list_center(i) {
                lists.push((i, j));
            }
            if let Some((head, j)) = g.variants.get(&i) {
                variants.push((i, *j));
                heads.push((i, self.head(head)));
            }
            if let Some(b) = p.upper {
                upper.push(format!("({i},{})", lower(b)));
            }
            if let Some(&name) = g.named_values.get(&i) {
                names.push((i, name));
            }
            if let Some(x) = env.packed.get(&i) {
                packed.push((i, self.block(x)));
            }
            if g.open_records.contains(&i) {
                opened.push(i);
            }
            if let Some(spread) = g.spreads.get(&i) {
                spreads.push((i, spread.tail, self.keys(spread.fixed.iter())));
            }
            if let Some(ids) = env.origins.get(&i) {
                origins.push((i, ids));
            }
            if g.provided.contains(&i) {
                provided.push(i);
            }
            if let Some(ids) = env.alternatives.get(&i) {
                alternatives.push((i, ids));
            }
        }
        let upper = upper.join(",");
        let effects = self.effects(g, env);
        let families = self.routes(g);
        let indexed = self.indexed;
        // These three unused tables serve scans of product bounds.
        // Boundary::read receives the scan's chosen alternatives.
        format!(
            "⟨⟨{n},{arrows:?},{products:?},{required:?},{optional:?},{lists:?},{variants:?},[],[],[]⟩,\
              {indexed:?},[{upper}],{names:?},{heads:?},{packed:?},{shared:?},{opened:?},\
              {spreads:?},{origins:?},{provided:?},{alternatives:?},{effects},{families}⟩"
        )
    }

    fn ty(&mut self, t: &Ty) -> String {
        let upper =
            |b: &Option<Bound>| b.map_or("none".to_owned(), |v| format!("(some {})", lower(v)));
        let mut children = Vec::new();
        let tag = match t {
            // The structural readback fixture has no positive top tag.
            Ty::Top => panic!("outside structural readback probe {t:?}"),
            Ty::Input(name, b) => format!("(.input {name} {})", upper(b)),
            Ty::Output(vars, b) => format!("(.output {vars:?} {})", lower(*b)),
            Ty::Arrow(input, rows, output) => {
                children.push(self.ty(input));
                children.push(self.ty(output));
                format!(
                    "(.arrow {} {})",
                    self.arrow(rows),
                    self.packets(rows, &mut children)
                )
            }
            Ty::List(center, item, b, _) => {
                children.push(self.ty(item));
                format!("(.list {center} {})", upper(b))
            }
            Ty::Enum(h, item) => {
                children.push(self.ty(item));
                format!("(.variant {:?})", self.head(h))
            }
            Ty::Packed(block) => format!("(.packed {})", self.block(block)),
            Ty::Union(parts) => {
                children.extend(parts.iter().map(|item| self.ty(item)));
                ".union".to_owned()
            }
            Ty::Product(fields, layout) => {
                let keys = self.keys(fields.keys());
                children.extend(fields.values().map(|t| self.ty(t)));
                let spread = if let Some(x) = &layout.spread {
                    children.push(self.ty(&x.tail));
                    format!("some {:?}", self.keys(x.fixed.iter()))
                } else {
                    "none".to_owned()
                };
                let mut sources = Vec::new();
                for origin in &layout.sources {
                    match origin {
                        defaults::Origin::Parameter(j) => sources.push(format!("some {j}")),
                        defaults::Origin::Literal(ty) => {
                            sources.push("none".to_owned());
                            children.push(self.ty(ty));
                        }
                    }
                }
                format!(
                    "(.product ⟨{},{keys:?},{},{:?},{},{spread},[{}]⟩)",
                    layout.id,
                    layout.open,
                    self.keys(layout.optional.iter()),
                    layout.auto,
                    sources.join(",")
                )
            }
        };
        format!(".node {tag} [{}]", children.join(","))
    }
}
