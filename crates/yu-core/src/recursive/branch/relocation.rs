//! A closed range uses only preceding text cells inside the same range.
//! The instruction buffers keep their original numbers. Addresses describe
//! the current placement directly, with no references to earlier versions.
use super::{Executable, Image, Instruction as I, Op, Value, image::Body};
use std::sync::{Arc, OnceLock};

pub(crate) struct Span {
    pub start: usize,
    pub previous: usize,
    pub len: usize,
}

#[derive(Debug)]
pub(super) struct Map {
    addresses: Arc<[Address]>,
    absolute: OnceLock<Executable>,
}

#[derive(Clone, Copy, Debug)]
pub(super) struct Address {
    bias: isize,
    // Maximum distance back to an operand. MAX excludes non-appends.
    back: usize,
}

impl Address {
    // Only derived from compiler-checked code. There is deliberately no
    // deserialization path for these facts.
    pub(super) fn read(slot: usize, body: &Body) -> Self {
        let distance = |op: &I| match op {
            I::Push(Value::Text(_)) => 0,
            I::Capture(i) if *i < slot => slot - i,
            _ => usize::MAX,
        };
        let back = match body.code.as_slice() {
            [l, r, I::Op(Op::Append), I::Return] => distance(l).max(distance(r)),
            _ => usize::MAX,
        };
        Self { bias: 0, back }
    }

    // InlineTree.Code.move_twice: the distance is invariant, even when
    // successive edits move different enclosing subtrees.
    pub(super) fn moved(self, offset: usize, delta: isize) -> Option<Self> {
        if self.back > offset {
            return None;
        }
        Some(Self {
            bias: self.bias.checked_add(delta)?,
            ..self
        })
    }

    pub(super) fn shifted(self) -> bool {
        self.bias != 0
    }
}

impl Map {
    pub(super) fn new(addresses: Arc<[Address]>) -> Box<Self> {
        Box::new(Self {
            addresses,
            absolute: OnceLock::new(),
        })
    }

    pub(super) fn bias(&self, index: usize) -> isize {
        self.addresses[index].bias
    }

    pub(super) fn export(&self, code: &Executable) -> &Executable {
        self.absolute
            .get_or_init(|| materialize(&self.addresses, code))
    }

    pub(super) fn into_export(self, code: Executable) -> Executable {
        self.absolute
            .into_inner()
            .unwrap_or_else(|| materialize(&self.addresses, &code))
    }
}

// Only consumers of the portable image pay for absolute operands.
// The exported format and the ordinary image loader are unchanged.
fn materialize(addresses: &[Address], exe: &Executable) -> Executable {
    let mut bodies = exe.0.bodies.clone();
    for (addr, body) in addresses.iter().zip(&mut bodies) {
        if !addr.shifted() {
            continue;
        }
        let code = body
            .code
            .iter()
            .map(|op| match op {
                I::Push(v) => I::Push(v.clone()),
                I::Capture(n) => I::Capture(n.checked_add_signed(addr.bias).expect("local read")),
                I::Op(Op::Append) => I::Op(Op::Append),
                I::Return => I::Return,
                _ => unreachable!("only string appends can be relocated"),
            })
            .collect();
        let entries = body
            .entries
            .each_ref()
            .map(|entry| entry.as_ref().map(|e| e.mask().entry(Vec::new())));
        *body = Arc::new(Body { code, entries });
    }
    Image {
        bodies,
        initializers: exe.0.initializers,
        layouts: Default::default(),
    }
    .link()
    .expect("closed initializer relocation")
}
