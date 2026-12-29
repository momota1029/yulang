//! Recognize the field reads and partition their domain along the actual
//! branches. A rule describes the whole successful row, including any
//! indexed update. Unaccounted arithmetic rejects the specialization.
use super::*;

pub(super) fn kernel(plan: &Plan<'_>) -> Option<Kernel> {
    let mut slots: Vec<_> = plan
        .words
        .iter()
        .map(|&n| Expr::Input(Input::Literal(n)))
        .collect();
    slots[..2].fill(Expr::State);
    let (separator, start) = fields(plan, &mut slots)?;
    let mut rules = Vec::new();
    let mut todo = vec![(start, Path::default())];
    // Plan slots other than 0 and 1 are single assignment. Each branch
    // has its own continuation and never reads a sibling's definitions.
    while let Some((mut pc, mut path)) = todo.pop() {
        loop {
            let action = *plan.code.get(pc)?;
            pc += 1;
            match action {
                Action::Binary(a, Arithmetic::Add, b, dst) => {
                    slots[dst] = match (slots[a], slots[b]) {
                        (Expr::State, Expr::Input(x)) => Expr::Add(a, x),
                        (Expr::Input(x), Expr::State) => Expr::Add(b, x),
                        _ => return None,
                    };
                    path.adds += 1;
                }
                Action::Binary(a, op, b, dst) => {
                    slots[dst] = Expr::Test(Test::new(slots[a].input()?, op, slots[b].input()?)?);
                }
                Action::Unless(x, target) => {
                    let Expr::Test(test) = slots[x] else {
                        return None;
                    };
                    let (yes, no) = test.split(path.region);
                    if let Some(region) = no {
                        todo.push((target, Path { region, ..path }));
                    }
                    let Some(region) = yes else { break };
                    path.region = region;
                }
                Action::Lookup(cell, key, dst) if path.lookup.is_none() => {
                    path.lookup = Some(Lookup {
                        cell,
                        key: slots[key].input()?,
                        dst,
                    });
                    slots[dst..dst + 2].fill(Expr::State);
                }
                Action::Finish(result, update) => {
                    rules.push(path.finish(&slots, result, update)?);
                    break;
                }
                Action::Retry => break,
                _ => return None,
            }
        }
    }
    (!rules.is_empty()).then_some(Kernel { separator, rules })
}

// A complete line contains LF, so a comparison to the empty literal
// before any other text operation is known false. The right field must
// have its trailing whitespace removed before decimal conversion.
fn fields(plan: &Plan<'_>, slots: &mut [Expr]) -> Option<(u8, usize)> {
    let code = &plan.code;
    let mut pc = match code.as_slice() {
        [
            Action::Same(0, y, dst) | Action::Same(y, 0, dst),
            Action::Unless(x, to),
            ..,
        ] if x == dst && *y != 0 && plan.texts[*y].is_empty() => *to,
        _ => 0,
    };
    let Action::Partition(0, sep, left) = *code.get(pc)? else {
        return None;
    };
    let &[separator] = plan.texts[sep].as_bytes() else {
        return None;
    };
    pc += 1;
    let mut trimmed = None;
    while let Some(&action) = code.get(pc) {
        match action {
            Action::Trim(i, Op::TrimEnd | Op::Trim, dst) if i == left + 1 => trimmed = Some(dst),
            Action::Decimal(i, dst) if i == left => slots[dst] = Expr::Input(Input::Column(0)),
            Action::Decimal(i, dst) if Some(i) == trimmed => {
                slots[dst] = Expr::Input(Input::Column(1))
            }
            _ => break,
        }
        pc += 1;
    }
    Some((separator, pc))
}

#[derive(Clone, Copy)]
enum Expr {
    State,
    Input(Input),
    Add(usize, Input),
    Test(Test),
}

impl Expr {
    fn input(self) -> Option<Input> {
        if let Self::Input(x) = self {
            Some(x)
        } else {
            None
        }
    }
}

#[derive(Clone, Copy, Default)]
struct Path {
    region: Region,
    lookup: Option<Lookup>,
    adds: usize,
}

impl Path {
    fn finish(self, slots: &[Expr], result: [usize; 2], update: Option<Update>) -> Option<Rule> {
        let mut adds = 0;
        let mut increment = |src, dst: usize| match slots[dst] {
            Expr::State if src == dst => Some(Input::Literal(0)),
            Expr::Add(old, x) if src == old => {
                adds += 1;
                Some(x)
            }
            _ => None,
        };
        let acc = [increment(0, result[0])?, increment(1, result[1])?];
        let group = match (self.lookup, update) {
            (None, None) => None,
            (Some(load), Some(write))
                if load.cell == write.cell && load.key == slots[write.index].input()? =>
            {
                let fields = [
                    increment(load.dst, write.fields[0])?,
                    increment(load.dst + 1, write.fields[1])?,
                ];
                Some((load, fields))
            }
            _ => return None,
        };
        // Each output has a distinct state source. This equality also
        // excludes a discarded checked addition that could overflow.
        (self.adds == adds).then_some(Rule {
            region: self.region,
            acc,
            group,
        })
    }
}

#[derive(Clone, Copy)]
struct Test {
    column: usize,
    cut: u64,
    lower: bool,
}

impl Test {
    fn new(a: Input, op: Arithmetic, b: Input) -> Option<Self> {
        use Arithmetic::{Greater, Less};
        use Input::{Column, Literal};
        let (column, n, lower) = match (a, op, b) {
            (Column(i), Less, Literal(n)) | (Literal(n), Greater, Column(i)) => (i, n, true),
            (Column(i), Greater, Literal(n)) | (Literal(n), Less, Column(i)) => (i, n, false),
            _ => return None,
        };
        // For nonnegative input, x > n is exactly x >= max(n + 1, 0).
        let cut = if lower {
            n.max(0) as u64
        } else {
            (i128::from(n) + 1).max(0) as u64
        };
        Some(Self { column, cut, lower })
    }

    fn split(self, region: Region) -> (Option<Region>, Option<Region>) {
        let i = self.column;
        let (mut lo, mut hi) = (region, region);
        lo.end[i] = lo.end[i].min(self.cut);
        hi.low[i] = hi.low[i].max(self.cut);
        let lo = (lo.low[i] < lo.end[i]).then_some(lo);
        let hi = (hi.low[i] < hi.end[i]).then_some(hi);
        if self.lower { (lo, hi) } else { (hi, lo) }
    }
}

impl Default for Region {
    fn default() -> Self {
        Self {
            low: [0; 2],
            end: [i64::MAX as u64 + 1; 2],
        }
    }
}
