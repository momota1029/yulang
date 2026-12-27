//! First-order functions still use logical symbols here. A cached
//! object has no source locations, runtime addresses or lifted arms.
use super::super::super::{K, children, modules, one, script::same_tree};
use super::{Function, Node, Parameter, Rc, Site, Symbols, Union, calls};
use rowan::GreenNode;
use smallvec::SmallVec;
mod extend;

#[derive(Default)]
pub(in super::super::super) struct Objects {
    names: Rc<Vec<Rc<str>>>,
    // Present only when every binding was a complete, saved function.
    closed: Vec<bool>,
    symbols: Option<Rc<Symbols>>,
    slots: Rc<Vec<Option<Saved>>>,
    pub generated: usize,
    pub reused: usize,
    pub reindexed: usize,
    pub extended: bool,
}

// Only the location-free rows survive publication. The sites belong
// exclusively to the current library, including after address assignment.
pub(super) struct Prefix {
    slots: Rc<Vec<Option<Saved>>>,
    pub(super) sites: Vec<Site>,
}

impl Prefix {
    pub(super) fn relocate(
        &self,
        id: usize,
        address: impl FnMut(usize) -> usize,
    ) -> Option<Function> {
        self.slots[id].as_ref()?.relocate(address)
    }
}

impl Objects {
    fn writable(&mut self) -> &mut Vec<Option<Saved>> {
        Rc::get_mut(&mut self.slots).expect("exclusive until library construction finishes")
    }

    pub(in super::super::super) fn acyclic_extension(&self) -> bool {
        self.extended && !self.closed.iter().any(|&compiled| compiled)
    }
}

pub(in super::super::super) struct Cache<'a> {
    pub old: &'a Objects,
    pub next: &'a mut Objects,
    // Local parsing certified one new binding, with no occurrence of its
    // name anywhere in the old flat script (including prelude reads).
    pub fresh: Option<usize>,
}

pub(super) struct Edits<'a> {
    old: &'a [Option<Saved>],
    next: &'a mut Objects,
    gap: Option<usize>,
}

pub(super) enum Object {
    Owned(Function, Option<Union>),
    Shared(Saved),
}

// The code carries the call operands from its original lowering. Both
// graph construction and linking use the current row in calls() order.
#[derive(Clone)]
pub(super) struct Saved {
    body: Rc<Lowered>,
    targets: Targets,
}

pub(super) type Targets = SmallVec<[usize; 2]>;

#[derive(Clone)]
struct Lowered {
    header: GreenNode,
    param: Parameter,
    rhs: GreenNode,
    code: Function,
}

impl<'a> Cache<'a> {
    // A type alias can change independently of the header. Resolve typed
    // headers again and compare the resulting parameter before reusing IR.
    pub(super) fn header(&self, i: usize, item: &Node) -> Option<(Rc<str>, Parameter, Node)> {
        // Binding ordinals are only hints. A shifted header must pass
        // exactly the same check as a hit at its original position.
        let lookup = |i: usize| {
            let entry = &self.old.slots.get(i)?.as_ref()?.body;
            (!entry.param.annotated()).then_some((i, entry))
        };
        let first = lookup(i);
        let shifted = if self.fresh.is_some() {
            i.checked_sub(1).and_then(lookup)
        } else {
            None
        };
        if first.is_none() && shifted.is_none() {
            return None;
        }
        let [head, body] = children(item, [K::BindingHeader, K::BindingBody]).ok()?;
        let (slot, entry) = first
            .into_iter()
            .chain(shifted)
            .find(|(_, entry)| same_tree(&entry.header, &head.green()))?;
        let name = self.old.names[slot].clone();
        let param = entry.param.clone();
        let rhs = one(&body, K::OperatorChain).ok()?;
        Some((name, param, rhs))
    }

    pub(super) fn start(self, candidates: &[(Rc<str>, Parameter, Node, bool)]) -> Edits<'a> {
        let Self { old, next, fresh } = self;
        next.writable().resize(candidates.len(), None);
        let mut gap = None;
        let slots = if old
            .names
            .iter()
            .eq(candidates.iter().map(|(name, ..)| name))
        {
            next.names = old.names.clone();
            &old.slots[..]
        } else {
            let names: Vec<_> = candidates.iter().map(|(name, ..)| name.clone()).collect();
            if fresh.is_some() {
                gap = insertion(&old.names, &names);
            }
            next.names = Rc::new(names);
            if gap.is_some() { &old.slots[..] } else { &[] }
        };
        Edits {
            old: slots,
            next,
            gap,
        }
    }
}

// Private shadows, values and unsupported parameters can all disappear
// during candidate selection. Only compare the filtered, unique names.
fn insertion(old: &[Rc<str>], new: &[Rc<str>]) -> Option<usize> {
    if new.len() != old.len() + 1 {
        return None;
    }
    let at = old.iter().zip(new).take_while(|(a, b)| a == b).count();
    (old[at..] == new[at + 1..]).then_some(at)
}

impl Edits<'_> {
    pub(super) fn remember(&mut self, bindings: usize, compiled: &[bool], symbols: &Rc<Symbols>) {
        if compiled.len() == bindings
            && symbols.len() == bindings
            && self.next.slots.len() == bindings
            && self.next.slots.iter().all(Option::is_some)
        {
            self.next.closed = compiled.to_vec();
            self.next.symbols = Some(symbols.clone());
        }
    }

    pub(super) fn load(
        &mut self,
        i: usize,
        param: &Parameter,
        rhs: &Node,
        checked_header: bool,
    ) -> Option<Object> {
        let prev = match self.gap {
            Some(at) if i == at => return None,
            Some(at) if i > at => i - 1,
            _ => i,
        };
        let entry = self.old.get(prev)?.as_ref()?;
        if &entry.body.param != param || !same_tree(&entry.body.rhs, &rhs.green()) {
            return None;
        }
        let mut saved = if let Some(at) = self.gap {
            entry.shifted(at)
        } else {
            entry.clone()
        };
        // Cache::header already compared the header for this unique name
        // on a hit. A miss can still reuse the code after a visibility or
        // whitespace edit. Publish the current header for Site::retained
        // without modifying the rollback snapshot.
        if !checked_header {
            let item = rhs.parent()?.parent()?;
            let syntax = item.green();
            let header = modules::binding_header(&syntax)?;
            if !same_tree(&saved.body.header, header) {
                Rc::make_mut(&mut saved.body).header = header.to_owned();
            }
        }
        if self.gap.is_some() {
            self.next.reindexed += 1;
        } else {
            self.next.reused += 1;
        }
        self.next.writable()[i] = Some(saved.clone());
        Some(Object::Shared(saved))
    }

    pub(super) fn save(
        &mut self,
        i: usize,
        param: Parameter,
        rhs: &Node,
        mut code: Function,
    ) -> Object {
        let mut targets = Targets::new();
        if !calls(&mut code, None, |t| targets.push(*t)) {
            return Object::Owned(code, param.input);
        }
        let Some(head) = rhs.parent().and_then(|body| body.prev_sibling()) else {
            return Object::Owned(code, param.input);
        };
        let entry = Saved {
            body: Rc::new(Lowered {
                header: head.green().into_owned(),
                param,
                rhs: rhs.green().into_owned(),
                code,
            }),
            targets,
        };
        self.next.generated += 1;
        self.next.writable()[i] = Some(entry.clone());
        Object::Shared(entry)
    }
}

impl Saved {
    fn relocate(&self, mut address: impl FnMut(usize) -> usize) -> Option<Function> {
        let mut f = self.body.code.clone();
        let mut targets = self.targets.iter();
        let linked = calls(&mut f, self.body.param.input, |t| {
            *t = address(*targets.next().expect("saved call operand"));
        });
        debug_assert!(targets.next().is_none());
        linked.then_some(f)
    }

    // Remap the last successful row, even when its code has
    // already survived several insertions.
    fn shifted(&self, at: usize) -> Self {
        let mut saved = self.clone();
        for t in &mut saved.targets {
            *t += usize::from(*t >= at);
        }
        saved
    }
}

impl Object {
    pub(super) fn dependencies(&mut self, edges: &mut Targets) -> bool {
        match self {
            Self::Owned(f, _) => calls(f, None, |target| edges.push(*target)),
            Self::Shared(e) => {
                edges.extend_from_slice(&e.targets);
                true
            }
        }
    }

    // Only reachable objects need a private copy for address patching.
    pub(super) fn relocate(self, mut address: impl FnMut(usize) -> usize) -> Option<Function> {
        match self {
            Self::Owned(mut f, input) => calls(&mut f, input, |t| *t = address(*t)).then_some(f),
            Self::Shared(e) => e.relocate(address),
        }
    }
}

#[test]
fn split_a_recursive_pair_then_link_in_a_different_order() {
    use super::Prelude;
    let lib = Prelude::standard().unwrap();
    let mut old = Objects::default();
    for (step, source) in [
        "our a x = b (b (a x))\nour b x = a x",
        "our a x = b (b (a x))\nour mid x = x\nour b x = a x",
        "our top x = x\nour a x = b (b (a x))\nour mid x = x\nour b x = a x",
    ]
    .into_iter()
    .enumerate()
    {
        let root = lib.parse(source.into()).unwrap();
        let mut next = Objects::default();
        let mut library = lib
            .recursive_library(
                || root.children(),
                &lib.exports,
                Some(Cache {
                    old: &old,
                    next: &mut next,
                    fresh: [None, Some(1), Some(0)][step],
                }),
            )
            .unwrap();
        let a = usize::from(step == 2);
        let b = step + 1;
        if step > 0 {
            assert!(next.extended);
            assert_eq!(next.reindexed, step + 1);
            let prev = old.slots.last().unwrap().as_ref().unwrap();
            let now = next.slots[b].as_ref().unwrap();
            assert!(Rc::ptr_eq(&prev.body, &now.body));
        }
        assert_eq!(
            next.slots[a].as_ref().unwrap().targets.as_slice(),
            [b, b, a]
        );
        assert_eq!(next.slots[b].as_ref().unwrap().targets.as_slice(), [a]);
        assert_eq!(library.compiled.iter().filter(|&&yes| yes).count(), 2);
        assert!(library.compiled[a] && library.compiled[b]);
        assert_eq!(library.activate(b).unwrap(), 1);
        assert_eq!(library.activate(a).unwrap(), 2);
        assert_eq!(library.functions.len(), 2);
        for (f, expected) in library.functions.iter_mut().zip([&[2][..], &[1, 1, 2]]) {
            let mut actual = Vec::new();
            assert!(calls(f, None, |t| actual.push(*t)));
            assert_eq!(actual, expected);
        }
        old = next;
    }
}
