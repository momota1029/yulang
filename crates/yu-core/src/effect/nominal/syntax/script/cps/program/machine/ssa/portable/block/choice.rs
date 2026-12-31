//! A comparison chooses a whole edge. The other edge has no arithmetic
//! checks to perform, and none of its slots can supply a result.
use super::*;

pub(super) struct Choice {
    pub(super) test: Test,
    pub(super) predicate: u8,
    pub(super) yes: Steps,
    pub(super) no: Steps,
    pub(super) params: SmallVec<[(u8, u8, u8); 16]>,
}

#[derive(Clone, Copy)]
pub(super) enum Test {
    Less(u8, u8),
    Equal(u8, u8),
}

impl Choice {
    pub(super) fn bind(code: &[(u16, Code)], slot: &impl Fn(Id) -> Option<u8>) -> Option<Self> {
        // The addresses in the compact stream include the four reads
        // and address calculations handled by pair_prefix.
        let &[(predicate, compare), (_, Code::If(test, alternate)), ..] = code.get(4..)? else {
            return None;
        };
        if predicate != test {
            return None;
        }
        let reg = |i: u16| slot(usize::from(i));
        let condition = match compare {
            Code::Less(a, b) => Test::Less(reg(a)?, reg(b)?),
            Code::Greater(a, b) => Test::Less(reg(b)?, reg(a)?),
            Code::Eq(a, b) => Test::Equal(reg(a)?, reg(b)?),
            _ => return None,
        };
        let alt = usize::from(alternate);
        let (jump, left) = code.get(6..alt)?.split_last()?;
        let (_, Code::Jump(end)) = *jump else {
            return None;
        };
        let join = usize::from(end);
        let yes = Step::bind(left, slot)?;
        let no = Step::bind(code.get(alt..join)?, slot)?;
        let tail = code.get(join..)?;
        if tail.len() > 16 {
            return None;
        }
        let mut params = SmallVec::new();
        for &(id, op) in tail {
            let Code::Phi(t, left, right) = op else {
                return None;
            };
            if test != t {
                return None;
            }
            params.push((reg(id)?, reg(left)?, reg(right)?));
        }
        Some(Self {
            test: condition,
            predicate: reg(predicate)?,
            yes,
            no,
            params,
        })
    }

    pub(super) fn last_output(&mut self) -> Option<&mut u8> {
        Some(&mut self.params.last_mut()?.0)
    }

    #[inline]
    pub(super) fn run(&self, bank: &mut Bank) -> Option<()> {
        let get = |i: u8| bank[usize::from(i)];
        let yes = match self.test {
            Test::Less(a, b) => get(a) < get(b),
            Test::Equal(a, b) => get(a) == get(b),
        };
        bank[self.predicate as usize] = i64::from(yes);
        Step::run(if yes { &self.yes } else { &self.no }, bank)?;
        // The parameters read only earlier definitions on their
        // incoming edge. A redirected accumulator is written last.
        for &(to, a, b) in &self.params {
            bank[to as usize] = bank[usize::from(if yes { a } else { b })];
        }
        Some(())
    }
}
