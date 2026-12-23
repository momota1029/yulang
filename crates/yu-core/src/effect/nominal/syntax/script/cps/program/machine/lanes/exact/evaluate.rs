//! Derive a transition on one consecutive interval. Determine the
//! increments first, then bound all reachable old states and validate
//! every instruction against those bounds. No samples or tolerance.
use super::*;

impl Columns {
    pub(super) fn evaluate(
        &self,
        code: &Kernel,
        grid: &Grid,
        env: &[i64; real::SLOTS],
        prefix: usize,
        row: usize,
        end: &mut usize,
    ) -> Option<Facts> {
        use Expr::*;
        let mut facts = Facts(SmallVec::new());
        for node in &code.nodes {
            let get = |id: Slot| facts.0[id as usize];
            let value = match node.op {
                Seed(k) => Fact::Number(Form::seed(k as usize), true),
                Item => match &grid.cols {
                    Axis::Range(first) => {
                        Fact::Number(Form::index(first.checked_sub(prefix as i64)?), true)
                    }
                    Axis::Values(xs) if node.kind == Kind::Real => {
                        Fact::Number(self.read(xs, prefix, row, end)?, false)
                    }
                    _ => return None,
                },
                Column(k) if node.kind == Kind::Real => Fact::Number(
                    self.read(grid.columns.get(k as usize)?, prefix, row, end)?,
                    false,
                ),
                Column(_) | Row => return None,
                Fixed(x) => Fact::literal(node.kind, x)?,
                Capture(k) => Fact::literal(node.kind, env[k as usize])?,
                Float(x) => Fact::Number(facts.number(x)?, true),
                Binary(op, x, y) => get(x).binary(op, get(y), row, end)?,
                Not(x) => match get(x) {
                    Fact::Truth(b) => Fact::Truth(!b),
                    _ => Fact::Unknown,
                },
                Choose(test, x, y) => match get(test) {
                    Fact::Truth(true) => get(x),
                    Fact::Truth(false) => get(y),
                    _ => get(x).join(get(y)),
                },
                Check(test, expected) => {
                    if !matches!(get(test), Fact::Truth(b) if b == expected) {
                        return None;
                    }
                    Fact::Truth(false)
                }
            };
            if let Fact::Number(f, _) = value {
                // Keep the scale bounded during symbolic arithmetic.
                // A second check below includes all old-state terms.
                let bound = f.bound(*end, &ZERO)?;
                if node.kind == Kind::Int && !bound.small_integer() {
                    return None;
                }
            }
            facts.0.push(value);
        }
        Some(facts)
    }
}

pub(super) struct Facts(SmallVec<[Fact; 24]>);

impl Facts {
    /// RegisterCalls.certified_prefix. Each field must be a translation
    /// of itself. Validation is simultaneous, so old fields can cancel
    /// in intermediate terms, including a compensated sum's residual.
    pub(super) fn advance(
        &self,
        code: &Kernel,
        mut state: State,
        start: usize,
        end: usize,
    ) -> Option<State> {
        let mut bounds = ZERO;
        for (k, &out) in code.outputs.iter().enumerate() {
            let seed = match code.nodes[k].kind {
                Kind::Real if state[k] != i64::MIN => Form::real(state[k])?,
                // A check loop deliberately returns an unchanged word.
                Kind::Int if out as usize == k && state[k] == 0 => Form::default(),
                _ => return None,
            };
            let Fact::Number(result, positive_zero) = self.0[out as usize] else {
                return None;
            };
            let change = result.add(Form::seed(k), true)?;
            if !change.independent() {
                return None;
            }
            bounds[k] = seed
                .bound(end, &ZERO)?
                .plus(change.bound(end, &ZERO)?.repeated(end - start)?)?;
            if out as usize != k {
                let bits = seed.add(change.total(start, end)?, false)?.bits()?;
                if !positive_zero {
                    return None;
                }
                state[k] = bits;
            }
        }
        self.validate(end, &bounds)?;
        Some(state)
    }

    pub(super) fn validate(&self, end: usize, old: &[Bound; MAX_FIELDS]) -> Option<()> {
        for &fact in &self.0 {
            if let Fact::Number(f, _) = fact {
                f.bound(end, old)?;
            }
        }
        Some(())
    }

    pub(super) fn number(&self, id: Slot) -> Option<Form> {
        match self.0[id as usize] {
            Fact::Number(f, _) => Some(f),
            _ => None,
        }
    }

    pub(super) fn positive_zero(&self, id: Slot) -> bool {
        matches!(self.0[id as usize], Fact::Number(_, true))
    }
}

#[derive(Clone, Copy)]
enum Fact {
    // The flag guarantees that any zero result is positive. The
    // numeric part alone suffices for comparisons and range bounds.
    Number(Form, bool),
    Truth(bool),
    Unknown,
}

impl Fact {
    fn literal(kind: Kind, bits: i64) -> Option<Self> {
        Some(match kind {
            Kind::Real => Self::Number(Form::real(bits)?, bits != i64::MIN),
            Kind::Int => Self::Number(Form::constant(bits), true),
            Kind::Bit => Self::Truth(bits != 0),
        })
    }

    fn join(self, rhs: Self) -> Self {
        match (self, rhs) {
            (Self::Number(a, x), Self::Number(b, y)) if a == b => Self::Number(a, x && y),
            (Self::Truth(x), Self::Truth(y)) if x == y => self,
            _ => Self::Unknown,
        }
    }

    fn binary(self, op: Arithmetic, rhs: Self, row: usize, end: &mut usize) -> Option<Self> {
        use Arithmetic::*;
        let (Self::Number(a, x), Self::Number(b, y)) = (self, rhs) else {
            // An unresolved comparison can still choose between two
            // equal forms. Never drop unknown arithmetic or a guard.
            return matches!(op, Less | Greater | Eq).then_some(Self::Unknown);
        };
        Some(match op {
            Add => Self::Number(a.add(b, false)?, x || y),
            Sub => Self::Number(a.add(b, true)?, x || b.nonzero_constant()),
            Mul => Self::Number(a.mul(b)?, false),
            Div => return None,
            Less | Greater | Eq => a
                .add(b, true)
                .and_then(|d| d.test(op, row, end))
                .map_or(Self::Unknown, Self::Truth),
        })
    }
}
