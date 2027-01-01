//! Simultaneous updates and reductions over ranges. Each fast path checks the exact
//! callback before replacing the original left-to-right traversal.
use super::*;
use batch::Source;

mod affine;
mod boolean;
mod tropical;

fn slot(s: Src) -> Option<u32> {
    match s {
        Src::Local(i) | Src::Take(i) => Some(i),
        _ => None,
    }
}

fn shifts(p: &Program, pc: usize, seeds: &[V], len: usize) -> Option<V> {
    let [
        Instr::Unpack(3, arg, count),
        Instr::Binary(dst, op @ (Arithmetic::Add | Arithmetic::Sub), x, y),
        Instr::Build(out, index),
        Instr::Return(ret),
        ..,
    ] = *p.code.get(pc..)?
    else {
        return None;
    };
    let n = seeds.len();
    if !(2..=power::MAX_ORDER).contains(&n)
        || n != count as usize
        || slot(arg)? != 1
        || dst != count + 3
        || out != dst
        || slot(ret)? != out
        || n > 2 && len < 512 * n
    {
        return None;
    }
    let Product::Tuple(outputs) = p.products[index as usize] else {
        return None;
    };
    let outputs = outputs.slice(p);
    if outputs.len() != n {
        return None;
    }
    // Number the initial sequence in the direction of the shift. Each
    // operand then denotes a lag and at least one names the oldest term.
    let reverse = slot(outputs[0])? == dst;
    let position = |i: usize| if reverse { n - 1 - i } else { i };
    let mut initial = [0; power::MAX_ORDER];
    for (i, value) in seeds.iter().enumerate() {
        let V::Small(v) = value else { return None };
        initial[position(i)] = *v;
        let expected = if position(i) == n - 1 {
            dst
        } else {
            3 + position(position(i) + 1) as u32
        };
        if slot(outputs[i])? != expected {
            return None;
        }
    }
    let lag = |s| {
        let i = slot(s)?.checked_sub(3)? as usize;
        if i >= n {
            return None;
        }
        Some(n - position(i))
    };
    let (a, b) = (lag(x)?, lag(y)?);
    if a.max(b) != n {
        return None;
    }
    let values = (0..n)
        .map(|i| {
            let t = len + position(i);
            V::pack(Value::Num(power::at(a, b, op == Arithmetic::Sub, t, |j| {
                initial[j]
            })))
        })
        .collect();
    Some(V::components(values))
}

// Every factor is an exact integer. Keep small chunks in one word,
// and multiply similarly sized operands up the tree.
fn product(lo: i64, n: usize) -> BigInt {
    if n > 64 {
        let half = n / 2;
        return product(lo, half) * product(lo + half as i64, n - half);
    }
    let mut result = BigInt::from(1);
    let mut acc = 1i64;
    for i in 0..n {
        let v = lo + i as i64;
        if let Some(t) = acc.checked_mul(v) {
            acc = t
        } else {
            result *= acc;
            acc = v;
        }
    }
    result * acc
}

fn integer(seed: &V) -> Option<BigInt> {
    match seed {
        V::Small(i) => Some(BigInt::from(*i)),
        V::Scalar(v) => {
            let Value::Num(i) = &**v else { return None };
            Some(i.clone())
        }
        _ => None,
    }
}

fn scalar(p: &Program, pc: usize, seed: &V, first: i64, last: i64, len: usize) -> Option<V> {
    let [Instr::Binary(3, op, a, b), Instr::Return(ret), ..] = *p.code.get(pc..)? else {
        return None;
    };
    let args = (slot(a)?, slot(b)?);
    if slot(ret)? != 3 || !matches!(args, (1, 2) | (2, 1)) {
        return None;
    }
    let start = integer(seed)?;
    let sum = || (i128::from(first) + i128::from(last)) * len as i128 / 2;
    let result = match op {
        Arithmetic::Add => start + sum(),
        Arithmetic::Sub if args.0 == 1 => start - sum(),
        // Every pair transforms s into (i+1) - (i - s) = s+1.
        Arithmetic::Sub if len.is_multiple_of(2) => start + len / 2,
        Arithmetic::Sub => BigInt::from(last) - start - len / 2,
        Arithmetic::Mul if first <= 0 && last >= 0 || start == BigInt::default() => {
            BigInt::default()
        }
        Arithmetic::Mul => start * product(first, len),
        _ => return None,
    };
    Some(V::pack(Value::Num(result)))
}

impl<const TRACE: bool> Machine<'_, TRACE> {
    pub(in super::super::super::super) fn range_fold(
        &mut self,
        id: u32,
        seq: Src,
        dst: usize,
        fresh: bool,
    ) -> Option<V> {
        let p = self.p;
        let f = &p.functions[id as usize];
        if !matches!(f.entry, Entry::Code)
            || f.arity != 2
            || f.lexical != 0
            || f.erased != 0
            || f.delayed != 0
            || f.records != 0
            || !f.lists.is_empty()
            || self.crossings != 0
        {
            return None;
        }
        let compound = match p.code.get(f.pc..)? {
            [Instr::Unpack(3, _, _), ..] => false,
            [
                Instr::Not(..)
                | Instr::Copy(..)
                | Instr::Unless(..)
                | Instr::Return(_)
                | Instr::Binary(_, Arithmetic::Eq, _, _),
                ..,
            ] if fresh && matches!(self.regs[dst], V::Bit(_)) => false,
            [
                Instr::Binary(3, Arithmetic::Less | Arithmetic::Greater, _, _),
                Instr::Unless(..),
                ..,
            ] if fresh => true,
            [
                Instr::Binary(3, Arithmetic::Add | Arithmetic::Mul | Arithmetic::Sub, a, b),
                next,
                ..,
            ] => {
                !matches!(next, Instr::Return(..))
                    || !matches!(
                        (slot(*a), slot(*b)),
                        (Some(1), Some(2)) | (Some(2), Some(1))
                    )
            }
            [
                Instr::Call {
                    dest: 3,
                    function: Src::Function(g),
                    ..
                },
                rest @ ..,
            ] if fresh && affine::accepts_call(p, *g, rest) => true,
            _ => return None,
        };
        let value = self.read(seq).ok()?;
        let (Source::Range(first), len) = Source::from(&value)? else {
            return None;
        };
        // Compound rows amortize the cost of replaying a callback sooner
        // than the direct reductions. Keep their thresholds separate.
        if !(8..=lanes::MAX_CELLS).contains(&len) || (!compound && len < 64) {
            return None;
        }
        let last = first.checked_add((len - 1) as i64)?;
        let (cost, root) = f.enter(
            p,
            id,
            self.calls.last().map(|r| r.root),
            CallMode::default(),
        );
        let budget = self.depth.checked_sub(self.used)?.checked_sub(cost)?;
        if compound {
            if !fresh {
                return None;
            }
            if let Some(plan) = affine::Plan::read(p, f.pc) {
                return self.ordered_fold(plan, root, budget, dst, first, last, len);
            }
        } else if let V::Bit(seed) = self.regs[dst] {
            return boolean::scalar(p, f.pc, seed, len);
        } else if let V::Tuple(xs, false) = &self.regs[dst] {
            if fresh && matches!(xs.first(), Some(V::Bit(_))) {
                return boolean::run(p, f.pc, xs, len);
            }
            if let Some(result) = shifts(p, f.pc, xs, len) {
                return Some(result);
            }
        } else {
            return scalar(p, f.pc, &self.regs[dst], first, last, len);
        }
        if !fresh || len < 64 {
            return None;
        }
        tropical::run(p, f.pc, &self.regs[dst], first, len)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn compare(src: &str, fast: usize) {
        let lib = Prelude::standard().unwrap();
        let (script, p) = lib.compile_cps_at(src.into(), None).unwrap();
        let mut expected = Vec::new();
        script
            .run_with_host(
                &mut expected,
                65536,
                crate::effect::nominal::syntax::script::Host::Preview,
            )
            .unwrap();
        let mut t = Report::default();
        let actual = execute::<false>(&p.0, 65536, &mut t, None).unwrap();
        assert_eq!(expected, actual);
        assert_eq!(t.wide_folds, fast, "{src}");
        for d in [0, 1, 2, 3, 5, 10] {
            assert_eq!(p.run(d), p.observe(d).map(|r| r.0), "{d}");
        }
    }

    #[test]
    fn increasing_and_reversed_tuple_windows_keep_both_outputs() {
        compare(
            r#"my f n = (0..<n).fold (2,-1) \(a,b) _ -> (b,a+b)
my g n = (0..<n).fold (5,3) \(a,b) _ -> (b-a,a)
say: (f 197, g 200, f 0)"#,
            2,
        );
    }

    #[test]
    fn the_seed_and_each_operand_order_matter() {
        compare(
            r#"my f n = (1..n).fold 3 \a i -> i*a
my g n = (5..n).fold 7 \a i -> i-a
my h n = (7..n).fold 23 \a i -> a-i
say: (f 225, g 126, g 127, h 140)"#,
            4,
        );
    }

    #[test]
    fn a_step_reading_the_element_is_not_a_fixed_shift() {
        compare(
            r#"my f n = (0..<n).fold (2,-1) \(a,b) i -> (b,a+i)
my g n = (0..<n).fold (5,3) \(a,b) _ -> (b-a,b)
say: (f 300,g 90)"#,
            0,
        );
    }

    #[test]
    fn balanced_products_keep_signs_and_minimum_factors() {
        for first in [i64::MIN, -250, -90, 19, i64::MAX - 251] {
            for n in [1, 64, 65, 129, 251] {
                let exact = (0..n).fold(BigInt::from(1), |acc, i| acc * (first + i as i64));
                assert_eq!(product(first, n), exact);
            }
        }
    }
}
