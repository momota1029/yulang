//! Lower reachable paths from just inside a for handler. An unsupported
//! instruction on one path may not prevent a disjoint path from completing.
//! Only forward branches are expanded. Bound both the depth and total work.
use super::*;

const LIMIT: usize = 256;
const MAX_BRANCHES: usize = 12;

#[derive(Clone, Copy)]
enum Name {
    Number(Slot, Kind),
    Array(Kind),
    Unused,
}

impl Name {
    fn scalar(self) -> Option<(Slot, Kind)> {
        match self {
            Self::Number(s, k) => Some((s, k)),
            _ => None,
        }
    }
    fn at(self, kind: Kind) -> Option<Slot> {
        let (s, k) = self.scalar()?;
        (kind == k).then_some(s)
    }
}

#[derive(Clone)]
struct Path {
    // Slot zero here is the iteration variable. No body instruction
    // may overwrite a pre-existing register or extend the live prefix.
    locals: SmallVec<[Name; 8]>,
    stores: SmallVec<[(Slot, Slot); MAX_FIELDS]>,
    indexed: Option<(Slot, Slot)>,
    calls: usize,
}

impl Path {
    fn write(&mut self, dst: u32, first: u32, name: Name) -> Option<()> {
        let index = dst.checked_sub(first)? as usize;
        if index == 0 || index > self.locals.len() {
            return None;
        }
        self.locals.truncate(index);
        self.locals.push(name);
        Some(())
    }
}

struct Builder<'a> {
    p: &'a Program,
    resolve: &'a dyn Fn(Place) -> Option<Repr>,
    first: u32,
    end: usize,
    fuel: usize,
    slots: usize,
    plan: Plan,
}

pub(super) fn build(
    p: &Program,
    pc: usize,
    item: u32,
    end: usize,
    resolve: &dyn Fn(Place) -> Option<Repr>,
) -> Option<Plan> {
    let mut b = Builder {
        p,
        resolve,
        first: item,
        end,
        fuel: LIMIT,
        slots: 2,
        plan: Plan {
            inputs: vec![],
            vector: None,
            literals: vec![],
            code: vec![],
            exits: vec![],
        },
    };
    let path = Path {
        locals: smallvec::smallvec![Name::Number(ITEM, Kind::Int)],
        stores: SmallVec::new(),
        indexed: None,
        calls: 0,
    };
    b.path(pc, path, 0)?;
    // A handler containing only an effect or a nested call has no
    // executable prefix. The existing silent and reduction paths own
    // loops without local state or indexed operands.
    let plan = b.plan;
    (!plan.exits.is_empty()
        && (plan.vector.is_some()
            || plan
                .inputs
                .iter()
                .any(|v| matches!(v.place, Place::Cell(_)))))
    .then_some(plan)
}

impl Builder<'_> {
    fn slot(&mut self) -> Option<Slot> {
        if self.slots >= real::SLOTS {
            return None;
        }
        self.slots += 1;
        Some((self.slots - 1) as Slot)
    }

    fn input(&mut self, place: Place) -> Option<Name> {
        if let Some(input) = self.plan.inputs.iter().find(|v| v.place == place) {
            return Some(Name::Number(input.slot, input.kind));
        }
        if let Some(v) = self.plan.vector
            && v.place == place
        {
            return Some(Name::Array(v.kind));
        }
        match (self.resolve)(place)? {
            Repr::Word(kind) => {
                let slot = self.slot()?;
                self.plan.inputs.push(Input { place, slot, kind });
                Some(Name::Number(slot, kind))
            }
            Repr::Vector(kind) if self.plan.vector.is_none() => {
                self.plan.vector = Some(Vector {
                    place,
                    kind,
                    written: false,
                });
                Some(Name::Array(kind))
            }
            _ => None,
        }
    }

    fn cell(&mut self, r: Src) -> Option<Name> {
        match r {
            Src::Local(i) if i < self.first.checked_sub(2)? => (),
            Src::Up(_) | Src::Global(_) => (),
            _ => return None,
        }
        self.input(Place::Cell(r))
    }

    fn read(&mut self, path: &Path, src: Src) -> Option<Name> {
        let (kind, x) = match src {
            Src::Local(i) | Src::Take(i) if i >= self.first => {
                return path.locals.get((i - self.first) as usize).copied();
            }
            Src::Local(i) if i < self.first.checked_sub(2)? => {
                return self.input(Place::Value(src));
            }
            Src::Global(_) | Src::Up(_) | Src::Const(_) => return self.input(Place::Value(src)),
            Src::Small(i) => (Kind::Int, i64::from(i)),
            Src::Bit(bit) => (Kind::Bit, i64::from(bit)),
            _ => return None,
        };
        let slot = self.slot()?;
        self.plan.literals.push((slot, x));
        Some(Name::Number(slot, kind))
    }

    fn store(&mut self, path: &mut Path, r: Src, x: Src, key: u32) -> Option<()> {
        let place = self.cell(r)?;
        let (src, t) = self.read(path, x)?.scalar()?;
        match (place, self.p.updates.get(key as usize)?.as_slice()) {
            (Name::Number(dst, k), []) if t == k => {
                if let Some((_, val)) = path.stores.iter_mut().find(|(i, _)| *i == dst) {
                    *val = src;
                } else {
                    if path.stores.len() == MAX_FIELDS {
                        return None;
                    }
                    path.stores.push((dst, src));
                }
            }
            (Name::Array(k), [PathItem::Index(at)]) if t == k && path.indexed.is_none() => {
                let index = self.read(path, *at)?.at(Kind::Int)?;
                self.plan.vector.as_mut()?.written = true;
                path.indexed = Some((index, src));
            }
            _ => return None,
        }
        Some(())
    }

    fn binary(&mut self, path: &Path, op: Arithmetic, x: Src, y: Src) -> Option<Name> {
        let (a, t) = self.read(path, x)?.scalar()?;
        let b = self.read(path, y)?.at(t)?;
        let kind = match op {
            Arithmetic::Eq => Kind::Bit,
            Arithmetic::Less | Arithmetic::Greater if t == Kind::Int => Kind::Bit,
            Arithmetic::Add | Arithmetic::Sub | Arithmetic::Mul if t == Kind::Int => Kind::Int,
            _ => return None,
        };
        let dst = self.slot()?;
        self.plan.code.push(Op::Binary(dst, op, a, b));
        Some(Name::Number(dst, kind))
    }

    fn path(&mut self, mut pc: usize, mut path: Path, depth: usize) -> Option<()> {
        if depth > MAX_BRANCHES {
            return None;
        }
        while pc < self.end {
            self.fuel = self.fuel.checked_sub(1)?;
            let op = *self.p.code.get(pc)?;
            pc += 1;
            let (dst, name) = match op {
                Instr::Copy(dst, x) => (dst, self.read(&path, x)?),
                Instr::Load(dst, r) => {
                    let value = match self.cell(r)? {
                        Name::Number(slot, t) => {
                            let from = path
                                .stores
                                .iter()
                                .find(|(k, _)| *k == slot)
                                .map_or(slot, |&(_, src)| src);
                            Name::Number(from, t)
                        }
                        array => array,
                    };
                    (dst, value)
                }
                Instr::Store(r, x, key) => {
                    self.store(&mut path, r, x, key)?;
                    continue;
                }
                Instr::Binary(dst, op, x, y) => (dst, self.binary(&path, op, x, y)?),
                Instr::Primitive(dst, Builtin::Native(op), args, _) => {
                    // The caller excluded closed scalar activations.
                    let Some(kind) = IntegerDivision::primitive(op) else {
                        break;
                    };
                    let &[x, y] = args.slice(self.p) else {
                        return None;
                    };
                    let a = self.read(&path, x)?.at(Kind::Int)?;
                    let b = self.read(&path, y)?.at(Kind::Int)?;
                    let out = self.slot()?;
                    self.plan.code.push(Op::Division(out, kind, a, b));
                    path.calls += 1;
                    (dst, Name::Number(out, Kind::Int))
                }
                Instr::Index(dst, x, i) if path.indexed.is_none() => {
                    let Name::Array(kind) = self.read(&path, x)? else {
                        return None;
                    };
                    let index = self.read(&path, i)?.at(Kind::Int)?;
                    let out = self.slot()?;
                    self.plan.code.push(Op::Lookup(out, index));
                    (dst, Name::Number(out, kind))
                }
                Instr::Not(dst, x) => {
                    let a = self.read(&path, x)?.at(Kind::Bit)?;
                    let out = self.slot()?;
                    self.plan.code.push(Op::Not(out, a));
                    (dst, Name::Number(out, Kind::Bit))
                }
                // A conditional statement with no else builds an empty
                // tag. No numeric operand can use the tag itself.
                Instr::Tag(dst, _, None) => (dst, Name::Unused),
                Instr::Unless(x, target) if target >= pc && target < self.end => {
                    let flag = self.read(&path, x)?.at(Kind::Bit)?;
                    let branch = self.plan.code.len();
                    self.plan.code.push(Op::Stop);
                    self.path(pc, path.clone(), depth + 1)?;
                    self.plan.code[branch] = Op::Unless(flag, self.plan.code.len() as u16);
                    pc = target;
                    continue;
                }
                Instr::Jump(target) if target >= pc && target < self.end => {
                    pc = target;
                    continue;
                }
                Instr::Leave(Src::Unit) => {
                    let exit = Exit {
                        writes: path.stores,
                        indexed: path.indexed,
                        calls: path.calls,
                    };
                    self.plan
                        .code
                        .push(Op::Commit(self.plan.exits.len() as u16));
                    self.plan.exits.push(exit);
                    return Some(());
                }
                // In particular, a Send goes back through Step, Enter
                // and the original visibility and continuation protocol.
                _ => break,
            };
            path.write(dst, self.first, name)?;
        }
        self.plan.code.push(Op::Stop);
        Some(())
    }
}
