//! Tabulate a choice between the old value and one independent
//! candidate. The bits encode answers, never an ordering of floats.
//! Taking a false branch of < does not imply >= in the presence of NaN.
use super::*;

pub(super) struct Choice {
    candidate: Slot,
    gate: Option<Slot>,
    tests: SmallVec<[(Arithmetic, Slot); 2]>,
    answers: u8,
}

impl Choice {
    pub(super) fn prepare(code: &Kernel, state: &[(Slot, Expr)]) -> Option<Self> {
        if state.len() < 3 || code.carried() != 1 || code.result() == Kind::Bit {
            return None;
        }
        let out = code.outputs[0];
        if !code.nodes[out as usize].uses.seed {
            return None;
        }
        let mut b = Builder {
            candidate: None,
            gate: None,
            tests: SmallVec::new(),
            answers: [0; 256],
        };
        for &(dst, op) in state {
            let answer = match op {
                Expr::Binary(op, x, y) => b.comparison(code, op, x, y)?,
                Expr::Not(x) => !b.table(code, x)?,
                Expr::Choose(c, x, y) => {
                    let test = b.table(code, c)?;
                    (test & b.table(code, x)?) | (!test & b.table(code, y)?)
                }
                // A guard, arithmetic or conversion depending on the
                // seed must still run in the original scalar loop.
                _ => return None,
            };
            b.answers[dst as usize] = answer;
        }
        Some(Self {
            candidate: b.candidate?,
            gate: b.gate,
            tests: b.tests,
            answers: b.answers[out as usize],
        })
    }

    pub(super) fn run(&self, kind: Kind, columns: &[Column], seed: i64, len: usize) -> i64 {
        match kind {
            Kind::Real => self.ordered(columns, seed, len, |x| f64::from_bits(x as u64)),
            _ => self.ordered(columns, seed, len, |x| x),
        }
    }

    #[inline]
    fn ordered<T: PartialOrd + Copy>(
        &self,
        columns: &[Column],
        mut word: i64,
        len: usize,
        unpack: impl Fn(i64) -> T,
    ) -> i64 {
        let values = &columns[self.candidate as usize];
        let gate = self.gate.map(|i| &columns[i as usize]);
        let compare = |k: usize| self.tests.get(k).map(|&(op, i)| (op, &columns[i as usize]));
        let (first, second) = (compare(0), compare(1));
        for (j, &new) in values[..len].iter().enumerate() {
            let old = unpack(word);
            let test = |c: Option<(Arithmetic, &Column)>| {
                let Some((op, values)) = c else { return false };
                let value = unpack(values[j]);
                match op {
                    Arithmetic::Less => old < value,
                    Arithmetic::Greater => old > value,
                    _ => old == value,
                }
            };
            let i = u8::from(test(first))
                | (u8::from(test(second)) << 1)
                | (u8::from(gate.is_some_and(|xs| xs[j] != 0)) << 2);
            if (self.answers >> i) & 1 != 0 {
                word = new;
            }
        }
        word
    }
}

struct Builder {
    candidate: Option<Slot>,
    gate: Option<Slot>,
    tests: SmallVec<[(Arithmetic, Slot); 2]>,
    answers: [u8; 256],
}

impl Builder {
    // Bit j of an entry represents its value under assignment j.
    // The seed at slot zero always stands for "keep" (all bits clear).
    fn table(&mut self, code: &Kernel, slot: Slot) -> Option<u8> {
        let n = code.nodes[slot as usize];
        if n.uses.seed {
            return Some(self.answers[slot as usize]);
        }
        if n.kind == Kind::Bit {
            return (*self.gate.get_or_insert(slot) == slot).then_some(VARIABLES[2]);
        }
        (*self.candidate.get_or_insert(slot) == slot).then_some(0xff)
    }

    fn comparison(&mut self, code: &Kernel, op: Arithmetic, x: Slot, y: Slot) -> Option<u8> {
        use Arithmetic::*;
        let pair = match (op, x, y) {
            (Less | Greater | Eq, 0, other) => (op, other),
            (Less, other, 0) => (Greater, other),
            (Greater, other, 0) => (Less, other),
            (Eq, other, 0) => (Eq, other),
            _ => return None,
        };
        if code.nodes[pair.1 as usize].uses.seed {
            return None;
        }
        if let Some(i) = self.tests.iter().position(|&q| q == pair) {
            return Some(VARIABLES[i]);
        }
        let column = *VARIABLES[..2].get(self.tests.len())?;
        self.tests.push(pair);
        Some(column)
    }
}
