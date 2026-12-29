//! Closed numeric calls with several frequently taken paths. A site
//! belongs to one machine and one immutable program. Pure tail calls
//! commit a parameter tuple on each back edge. When a sibling's return
//! is still pending, only an entire successful tree can commit.
use super::*;
use native::Function as Code;

pub(super) mod lists;
mod lower;
mod range;

const MAX_ARGS: usize = 8;
const WARMUP: usize = 128;
// In words. One return label followed by a live prefix of local slots.
const FRAME: usize = 16;
const HEADER: usize = MAX_ARGS + 1;
const FRAMES: usize = 256;

#[derive(Default)]
pub(in super::super) struct Cache(Vec<Site>, Vec<i64>, range::Sites);

impl Cache {
    fn site(&mut self, p: &Program, id: u32, args: &[Word]) -> Option<usize> {
        if !(2..=MAX_ARGS).contains(&args.len()) {
            return None;
        }
        if let Some(i) = self.0.iter().position(|s| s.matches(id, args)) {
            return Some(i);
        }
        let func = &p.functions[id as usize];
        if self.0.len() == 8
            || !func.charged
            || func.arity != args.len()
            || func.lexical != 0
            || func.erased != 0
            || func.delayed != 0
            || !matches!(func.entry, Entry::Code)
        {
            return None;
        }
        let mut kinds = SmallVec::new();
        for &arg in args {
            let kind @ (Kind::Int | Kind::Real) = Kind::of(arg)? else {
                return None;
            };
            kinds.push(kind);
        }
        let index = self.0.len();
        self.0.push(Site {
            id,
            kinds,
            pending: WARMUP,
            nested: false,
            code: None,
        });
        Some(index)
    }

    // Count distinct hot entries, not just iterations. A single long
    // integer path already has a cheap loop in direct::integer.
    pub(in super::super) fn warm(&mut self, p: &Program, constants: &[V], id: u32, args: &[Word]) {
        self.warm_many(p, constants, id, args, 1);
    }

    pub(in super::super) fn warm_many(
        &mut self,
        p: &Program,
        constants: &[V],
        id: u32,
        args: &[Word],
        entries: usize,
    ) {
        let Some(index) = self.site(p, id, args) else {
            return;
        };
        let site = &mut self.0[index];
        if site.pending != 0 {
            site.pending = site.pending.saturating_sub(entries);
            if site.pending == 0 {
                site.code = Code::new(|m| lower::compile(m, p, constants, site));
            }
        }
    }

    // A large tree may have only one entry from outside the direct loop.
    // Check for a self call after many non-tail calls in that loop.
    pub(in super::super) fn subtree(
        &mut self,
        p: &Program,
        constants: &[V],
        id: u32,
        args: &mut [Word],
        remaining: usize,
    ) -> Option<Word> {
        let i = self.site(p, id, args)?;
        let site = &mut self.0[i];
        if site.pending != 0 && site.kinds.iter().all(|k| *k == Kind::Int) {
            site.pending = 0;
            site.nested = true;
            site.code = Code::new(|m| lower::compile(m, p, constants, site));
        }
        if !site.nested {
            return None;
        }
        self.execute(i, remaining, args)
    }

    #[inline]
    pub(in super::super) fn run(
        &mut self,
        remaining: usize,
        id: u32,
        args: &mut [Word],
    ) -> Option<Word> {
        let i = self
            .0
            .iter()
            .position(|s| s.code.is_some() && s.matches(id, args))?;
        self.execute(i, remaining, args)
    }

    fn execute(&mut self, i: usize, remaining: usize, args: &mut [Word]) -> Option<Word> {
        let site = &mut self.0[i];
        let ptr = site.code.as_ref()?.pointer()?;
        let mut inline = [0i64; MAX_ARGS];
        let bank = if site.nested {
            self.1.resize(HEADER + FRAMES * FRAME, 0);
            self.1[MAX_ARGS] = remaining.min(FRAMES) as i64;
            self.1.as_mut_slice()
        } else {
            &mut inline[..]
        };
        for (slot, (&kind, &x)) in bank.iter_mut().zip(site.kinds.iter().zip(args.iter())) {
            *slot = kind.pack(x)?;
        }
        // SAFETY: lower::compile checks the 64-bit ABI and arity. The
        // inline bank only exposes the arguments. For a nested site,
        // lower::stack guards every push below the initialized frame
        // limit and every pop above the base. The code and exclusive
        // bank live throughout this call and neither pointer escapes.
        type Entry = unsafe extern "C" fn(*mut i64) -> i64;
        let run = unsafe { std::mem::transmute::<*const u8, Entry>(ptr) };
        match unsafe { run(bank.as_mut_ptr()) } {
            1 => Some(Kind::Int.unpack(bank[0])),
            2 => Some(Kind::Real.unpack(bank[0])),
            3 => Some(Kind::Bit.unpack(bank[0])),
            _ if site.nested => {
                // All private frames are dead. Don't repeat a failed
                // speculative traversal during ordinary execution.
                site.code = None;
                None
            }
            _ => {
                for ((arg, &kind), &value) in args.iter_mut().zip(&site.kinds).zip(bank.iter()) {
                    *arg = kind.unpack(value);
                }
                None
            }
        }
    }
}

struct Site {
    id: u32,
    kinds: SmallVec<[Kind; MAX_ARGS]>,
    pending: usize,
    nested: bool,
    code: Option<Code>,
}

impl Site {
    fn matches(&self, id: u32, args: &[Word]) -> bool {
        self.id == id
            && self.kinds.len() == args.len()
            && self
                .kinds
                .iter()
                .zip(args)
                .all(|(&k, &x)| Kind::of(x) == Some(k))
    }
}

#[cfg(test)]
mod tests;
