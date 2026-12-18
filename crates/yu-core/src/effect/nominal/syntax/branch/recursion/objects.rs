//! First-order functions still use logical symbols here. A cached
//! object has no source locations, runtime addresses or lifted arms.
use super::super::super::{K, children, one};
use super::{Function, Node, Parameter, Rc, Union, calls};
use rowan::GreenNode;

#[derive(Default)]
pub(in super::super::super) struct Objects {
    names: Rc<Vec<String>>,
    slots: Vec<Option<Rc<Lowered>>>,
    pub generated: usize,
    pub reused: usize,
}

pub(super) struct Edits<'a> {
    old: &'a [Option<Rc<Lowered>>],
    next: &'a mut Objects,
}

pub(super) enum Object {
    Owned(Function, Option<Union>),
    Shared(Rc<Lowered>),
}

pub(super) struct Lowered {
    header: GreenNode,
    param: Parameter,
    rhs: GreenNode,
    code: Function,
    targets: Vec<usize>,
}

impl Objects {
    // A type alias can change independently of the header. Resolve typed
    // headers again and compare the resulting parameter before reusing IR.
    pub(super) fn header(&self, i: usize, item: &Node) -> Option<(String, Parameter, Node)> {
        let entry = self.slots.get(i)?.as_ref()?;
        if entry.param.annotated() {
            return None;
        }
        let [head, body] = children(item, [K::BindingHeader, K::BindingBody]).ok()?;
        if &*entry.header != head.green().as_ref() {
            return None;
        }
        let rhs = one(&body, K::OperatorChain).ok()?;
        Some((self.names[i].clone(), entry.param.clone(), rhs))
    }

    pub(super) fn start<'a>(
        &'a mut self,
        old: &'a Self,
        candidates: &[(String, Parameter, Node)],
    ) -> Edits<'a> {
        self.slots.resize(candidates.len(), None);
        let old = if old
            .names
            .iter()
            .eq(candidates.iter().map(|(name, ..)| name))
        {
            self.names = old.names.clone();
            &old.slots[..]
        } else {
            self.names = Rc::new(candidates.iter().map(|(name, ..)| name.clone()).collect());
            &[]
        };
        Edits { old, next: self }
    }
}

impl Edits<'_> {
    pub(super) fn load(&mut self, i: usize, param: &Parameter, rhs: &Node) -> Option<Object> {
        let entry = self.old.get(i)?.as_ref()?;
        if &entry.param != param || &*entry.rhs != rhs.green().as_ref() {
            return None;
        }
        self.next.slots[i] = Some(entry.clone());
        self.next.reused += 1;
        Some(Object::Shared(entry.clone()))
    }

    pub(super) fn save(
        &mut self,
        i: usize,
        param: Parameter,
        rhs: &Node,
        mut code: Function,
    ) -> Object {
        let mut targets = Vec::new();
        if !calls(&mut code, None, |t| targets.push(*t)) {
            return Object::Owned(code, param.input);
        }
        let Some(head) = rhs.parent().and_then(|body| body.prev_sibling()) else {
            return Object::Owned(code, param.input);
        };
        let entry = Rc::new(Lowered {
            header: head.green().into_owned(),
            param,
            rhs: rhs.green().into_owned(),
            code,
            targets,
        });
        self.next.generated += 1;
        self.next.slots[i] = Some(entry.clone());
        Object::Shared(entry)
    }
}

impl Object {
    pub(super) fn dependencies(&mut self, edges: &mut Vec<usize>) -> bool {
        match self {
            Self::Owned(f, _) => calls(f, None, |target| edges.push(*target)),
            Self::Shared(e) => {
                edges.extend_from_slice(&e.targets);
                true
            }
        }
    }

    // Only reachable objects need a private copy for address patching.
    pub(super) fn relocatable(self) -> (Function, Option<Union>) {
        match self {
            Self::Owned(f, input) => (f, input),
            Self::Shared(e) => (e.code.clone(), e.param.input),
        }
    }
}
