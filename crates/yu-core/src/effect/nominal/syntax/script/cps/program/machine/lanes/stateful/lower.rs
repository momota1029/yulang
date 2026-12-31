//! Lower reachable paths from just inside a for handler. An unsupported
//! instruction on one path may not prevent a disjoint path from completing.
//! Only forward branches are expanded. Bound both the depth and total work.
use super::*;

mod fill;

const LIMIT: usize = 256;
const MAX_BRANCHES: usize = 12;

#[derive(Clone, Copy)]
enum Name {
    Number(Slot, Kind),
    // Column, element kind and number of stores visible at the load.
    // Copies keep the same prefix even across later stores.
    Array(Slot, Kind, u8),
    Table,
    Row(rows::Fields),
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
    indexed: Stores,
    rows: rows::Writes,
    // Reads that dominate this path. Branches inherit the prefix,
    // never a sibling's reads. Slots are single-assignment until Commit.
    reads: [Option<(Slot, Slot, Slot)>; MAX_ARRAYS],
    // Ordered.reuse. A repeated subscript like i+1 can then forward
    // directly from a store, including through a saved array version.
    integers: [Option<(Arithmetic, Slot, Slot, Slot)>; MAX_STORES],
    facts: [u64; 2],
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
    request: Request,
    control: &'a [Arm],
    slots: usize,
    plan: Plan,
}

pub(super) fn build(
    p: &Program,
    pc: usize,
    item: u32,
    end: usize,
    resolve: &dyn Fn(Place) -> Option<Repr>,
) -> Option<Runner> {
    let Instr::Enter(table, _) = p.code[pc - 1] else {
        return None;
    };
    let mut b = Builder {
        control: &p.handlers[table].arms,
        p,
        resolve,
        first: item,
        end,
        fuel: LIMIT,
        request: Request::None,
        slots: 2,
        plan: Plan {
            inner: None,
            table: None,
            inputs: vec![],
            vectors: SmallVec::new(),
            literals: vec![],
            code: vec![],
            exits: vec![],
        },
    };
    let path = Path {
        locals: smallvec::smallvec![Name::Number(ITEM, Kind::Int)],
        stores: SmallVec::new(),
        indexed: Stores::default(),
        rows: SmallVec::new(),
        reads: [None; MAX_ARRAYS],
        integers: [None; MAX_STORES],
        facts: [0; 2],
        calls: 0,
    };
    b.path(pc, path, 0)?;
    // A handler containing only an effect or a nested call has no
    // executable prefix. The existing silent and reduction paths own
    // loops without local state or indexed operands.
    let plan = b.plan;
    (!plan.exits.is_empty()
        && (plan.table.is_some()
            || !plan.vectors.is_empty()
            || plan
                .inputs
                .iter()
                .any(|v| matches!(v.place, Place::Cell(_)))))
    .then(|| Runner::new(Arc::new(plan), b.request))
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
        if let Some(i) = self.plan.vectors.iter().position(|v| v.place == place) {
            return Some(Name::Array(i as Slot, self.plan.vectors[i].kind, 0));
        }
        if self.plan.table.is_some_and(|t| t.place == place) {
            return Some(Name::Table);
        }
        match (self.resolve)(place)? {
            Repr::Word(kind) => {
                let slot = self.slot()?;
                self.plan.inputs.push(Input { place, slot, kind });
                Some(Name::Number(slot, kind))
            }
            Repr::Table(layout) if self.plan.table.is_none() && self.plan.vectors.is_empty() => {
                self.plan.table = Some(rows::Table { place, layout });
                Some(Name::Table)
            }
            Repr::Vector(kind)
                if self.plan.vectors.len() < MAX_ARRAYS && self.plan.table.is_none() =>
            {
                let id = self.plan.vectors.len() as Slot;
                self.plan.vectors.push(Vector {
                    place,
                    kind,
                    written: false,
                });
                Some(Name::Array(id, kind, 0))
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
            Src::Unit => return Some(Name::Unused),
            _ => return None,
        };
        if let Some(&(slot, _)) = self.plan.literals.iter().find(|&&(_, val)| val == x) {
            return Some(Name::Number(slot, kind));
        }
        let slot = self.slot()?;
        self.plan.literals.push((slot, x));
        Some(Name::Number(slot, kind))
    }

    fn store(&mut self, path: &mut Path, r: Src, x: Src, key: u32) -> Option<()> {
        let place = self.cell(r)?;
        if let Name::Table = place {
            let [PathItem::Index(at)] = self.p.updates.get(key as usize)?.as_slice() else {
                return None;
            };
            let Name::Row(values) = self.read(path, x)? else {
                return None;
            };
            let index = self.read(path, *at)?.at(Kind::Int)?;
            if path.rows.len() >= MAX_FIELDS {
                return None;
            }
            path.rows.push((index, values));
            return Some(());
        }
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
            (Name::Array(id, k, _), [PathItem::Index(at)]) if t == k => {
                let index = self.read(path, *at)?.at(Kind::Int)?;
                path.indexed.push((id, index, src))?;
            }
            _ => return None,
        }
        Some(())
    }

    // Ordered.read and Ordered.latest. The most recent exact match
    // supplies a checked base at Commit. Later indices may still alias it.
    fn updated(&mut self, path: &mut Path, id: Slot, index: Slot, visible: u8) -> Option<Slot> {
        let stores = path.indexed;
        let writes = stores.as_slice().get(..visible as usize)?;
        let (mut prior, rest) = match writes
            .iter()
            .rposition(|&(col, at, _)| col == id && at == index)
        {
            Some(i) => (writes[i].2, &writes[i + 1..]),
            None => (self.lookup(path, id, index, 1)?, writes),
        };
        for &(col, at, value) in rest {
            if col == id {
                let out = self.slot()?;
                self.plan
                    .code
                    .push(Op::Forward(out, index, at, value, prior));
                prior = out;
            }
        }
        Some(prior)
    }

    // Lookup always reads the input version. Never cache a forwarded
    // word here, even when the original local has gone out of scope.
    // A table and individual vectors never coexist. Consequently each
    // id has one fixed width, including on reuses of a dominating read.
    fn lookup(&mut self, path: &mut Path, id: Slot, index: Slot, width: usize) -> Option<Slot> {
        if let Some(&(_, _, out)) = path
            .reads
            .iter()
            .flatten()
            .find(|&&(a, i, _)| a == id && i == index)
        {
            return Some(out);
        }
        let out = self.slot()?;
        for _ in 1..width {
            self.slot()?;
        }
        self.plan.code.push(Op::Lookup(out, id, index));
        path.reads.rotate_right(1);
        path.reads[0] = Some((id, index, out));
        Some(out)
    }

    fn binary(&mut self, path: &mut Path, op: Arithmetic, x: Src, y: Src) -> Option<Name> {
        let (a, t) = self.read(path, x)?.scalar()?;
        let b = self.read(path, y)?.at(t)?;
        use Arithmetic::*;
        use Predicate::*;
        if t == Kind::Int && matches!(op, Add | Sub | Mul) {
            if let Some(&(_, _, _, dst)) = path
                .integers
                .iter()
                .flatten()
                .find(|&&(prev, x, y, _)| (prev, x, y) == (op, a, b))
            {
                return Some(Name::Number(dst, t));
            }
            let dst = self.slot()?;
            path.integers.rotate_right(1);
            path.integers[0] = Some((op, a, b, dst));
            self.plan.code.push(Op::Binary(dst, t, op, a, b));
            return Some(Name::Number(dst, t));
        }
        let dst = self.slot()?;
        // Both reads have already succeeded in source order. Only the
        // slots change places for greater-than, including unordered reals.
        let (test, x, y) = match (t, op) {
            (Kind::Real, Add | Sub | Mul | Div) => {
                self.plan.code.push(Op::Binary(dst, t, op, a, b));
                return Some(Name::Number(dst, t));
            }
            (Kind::Bit | Kind::Int, Eq) => (WordEqual, a, b),
            (Kind::Int, Less) => (WordLess, a, b),
            (Kind::Int, Greater) => (WordLess, b, a),
            (Kind::Real, Eq) => (RealEqual, a, b),
            (Kind::Real, Less) => (RealLess, a, b),
            (Kind::Real, Greater) => (RealLess, b, a),
            _ => return None,
        };
        self.plan.code.push(Op::Compare(
            Comparison {
                dst,
                test,
                x,
                y,
                inverse: None,
            },
            0,
        ));
        Some(Name::Number(dst, Kind::Bit))
    }

    // Word slots have one definition along a path. After a short
    // circuit, a later test of that bit has only one successor.
    fn known(&self, path: &Path, bit: Slot) -> Option<bool> {
        const { assert!(real::SLOTS <= u64::BITS as usize) };
        for val in [false, true] {
            if path.facts[val as usize] & (1 << bit) != 0 {
                return Some(val);
            }
        }
        self.plan
            .literals
            .iter()
            .find(|&&(i, _)| i == bit)
            .map(|&(_, x)| x != 0)
    }

    fn commit(&mut self, path: Path, fill: Option<Fill>) -> Option<()> {
        // A store on a path ending in Stop never needs a writable column.
        let writes = path.indexed.as_slice();
        let indexed = match (fill, writes) {
            (Some(fill), []) => Some(Indexed::Range(fill)),
            (Some(_), _) => return None,
            (None, []) => None,
            (None, &[(id, i, x)]) => Some(Indexed::One(id, i, x)),
            (None, _) => Some(Indexed::Many(path.indexed)),
        };
        for &(id, _, _) in writes {
            self.plan.vectors[id as usize].written = true;
        }
        let exit = Exit {
            writes: path.stores,
            indexed,
            rows: path.rows.into_boxed_slice(),
            calls: path.calls,
        };
        self.plan
            .code
            .push(Op::Commit(self.plan.exits.len() as u16));
        self.plan.exits.push(exit);
        Some(())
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
                        Name::Array(id, kind, _) => Name::Array(id, kind, path.indexed.len),
                        array => array,
                    };
                    (dst, value)
                }
                Instr::Store(r, x, key) => {
                    self.store(&mut path, r, x, key)?;
                    continue;
                }
                Instr::Binary(dst, op, x, y) => (dst, self.binary(&mut path, op, x, y)?),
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
                Instr::Index(dst, x, i) if path.rows.is_empty() => {
                    let receiver = self.read(&path, x)?;
                    let index = self.read(&path, i)?.at(Kind::Int)?;
                    match receiver {
                        Name::Array(id, kind, visible) => (
                            dst,
                            Name::Number(self.updated(&mut path, id, index, visible)?, kind),
                        ),
                        Name::Table => {
                            let width = self.p.layouts[self.plan.table?.layout].keys.len();
                            let start = self.lookup(&mut path, 0, index, width)?;
                            let mut values = [0; MAX_ARRAYS];
                            for (id, field) in values[..width].iter_mut().enumerate() {
                                *field = start + id as Slot;
                            }
                            (dst, Name::Row(values))
                        }
                        _ => return None,
                    }
                }
                Instr::Project(dst, x, key) if self.plan.table.is_some() => {
                    let Name::Row(values) = self.read(&path, x)? else {
                        return None;
                    };
                    let layout = &self.p.layouts[self.plan.table?.layout];
                    let i = match &self.p.projections[key as usize] {
                        Projection::Named(name) => layout.field(name).ok()?,
                        Projection::Item(i) if *i < layout.keys.len() => *i,
                        _ => return None,
                    };
                    (dst, Name::Number(values[i], Kind::Int))
                }
                Instr::Call {
                    dest,
                    function: Src::Function(id),
                    args,
                    edge: Edge::Ordinary,
                    tail: false,
                } if self.plan.table.is_some() => {
                    let f = &self.p.functions[id as usize];
                    let Entry::Structure(layout) = f.entry else {
                        break;
                    };
                    // The ordinary entry must construct the row without
                    // charging depth, crossing a boundary or executing code.
                    if layout != self.plan.table?.layout
                        || f.arity != args.count as usize
                        || f.arity != self.p.layouts[layout].keys.len()
                        || f.charged
                        || !matches!(f.depth, Depth::Closed)
                    {
                        return None;
                    }
                    let mut values = [0; MAX_ARRAYS];
                    for (field, &src) in values.iter_mut().zip(args.slice(self.p)) {
                        *field = self.read(&path, src)?.at(Kind::Int)?;
                    }
                    (dest, Name::Row(values))
                }
                Instr::Not(dst, x) => {
                    let a = self.read(&path, x)?.at(Kind::Bit)?;
                    let out = self.slot()?;
                    if let Some(x) = self.known(&path, a) {
                        path.facts[(!x) as usize] |= 1 << out;
                    }
                    if let Some(Op::Compare(c, 0)) = self.plan.code.last_mut()
                        && c.inverse.is_none()
                        && c.dst == a
                    {
                        c.inverse = Some(NonZeroU8::new(out)?);
                    } else {
                        self.plan.code.push(Op::Not(out, a));
                    }
                    (dst, Name::Number(out, Kind::Bit))
                }
                // A statement without an else constructs nil or just ().
                // Preserve the payload's effects. As with a unit, any
                // consumer needing the tag will decline this path.
                Instr::Tag(dst, _, payload)
                    if match payload {
                        None | Some(Src::Unit) => true,
                        Some(src @ (Src::Local(i) | Src::Take(i))) if i >= self.first => {
                            matches!(self.read(&path, src), Some(Name::Unused))
                        }
                        _ => false,
                    } =>
                {
                    (dst, Name::Unused)
                }
                Instr::Unless(x, target) if target >= pc && target < self.end => {
                    let flag = self.read(&path, x)?.at(Kind::Bit)?;
                    if let Some(yes) = self.known(&path, flag) {
                        if !yes {
                            pc = target;
                        }
                        continue;
                    }
                    // Reserve a forward edge before lowering the first
                    // child. It cannot absorb the child's first test.
                    if let Some(Op::Compare(c, edge @ 0)) = self.plan.code.last_mut()
                        && c.inverse.map_or(c.dst, NonZeroU8::get) == flag
                    {
                        *edge = u16::MAX;
                    } else {
                        self.plan.code.push(Op::Stop);
                    }
                    let branch = self.plan.code.len() - 1;
                    let mut yes = path.clone();
                    yes.facts[1] |= 1 << flag;
                    self.path(pc, yes, depth + 1)?;
                    path.facts[0] |= 1 << flag;
                    let skip = self.plan.code.len() as u16;
                    match &mut self.plan.code[branch] {
                        Op::Compare(_, edge) => *edge = skip,
                        op => *op = Op::Unless(flag, skip),
                    }
                    pc = target;
                    continue;
                }
                Instr::Jump(target) if target >= pc && target < self.end => {
                    pc = target;
                    continue;
                }
                Instr::Range(..) if self.plan.table.is_none() => {
                    let Some(fill) = self.fill(&path, pc - 1) else {
                        break;
                    };
                    return self.commit(path, Some(fill));
                }
                Instr::Leave(Src::Unit) => {
                    return self.commit(path, None);
                }
                // An outer handler may supply a closed response even to ().
                // The loop's own last, next and redo remain local exits.
                Instr::Send(_, key, payload) => {
                    if !self.control.iter().any(|a| a.operation == key) {
                        if !matches!(payload, Src::Unit) {
                            self.request = Request::Value;
                        } else if matches!(self.request, Request::None) {
                            self.request = Request::Unit(key);
                        }
                    }
                    break;
                }
                _ => break,
            };
            path.write(dst, self.first, name)?;
        }
        self.plan.code.push(Op::Stop);
        Some(())
    }
}
