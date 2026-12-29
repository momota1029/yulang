//! Pure numeric tail calls with more than one frequently taken path.
//! A site belongs to one machine and one immutable program. The current
//! parameter tuple is the only state at a back edge, including on failure.
use super::*;
use native::Function as Code;

mod lower;

#[derive(Default)]
pub(in super::super) struct Cache(Vec<Site>);

impl Cache {
    // Count distinct hot entries, not just iterations. A single long
    // integer path already has a cheap loop in direct::integer.
    pub(in super::super) fn warm(&mut self, p: &Program, constants: &[V], id: u32, args: &[Word]) {
        if !(2..=MAX_ARGS).contains(&args.len()) {
            return;
        }
        let site = if let Some(i) = self.0.iter().position(|s| s.matches(id, args)) {
            &mut self.0[i]
        } else {
            if self.0.len() == 8 {
                return;
            }
            let func = &p.functions[id as usize];
            let mode = CallMode {
                tail: true,
                edge: Edge::Ordinary,
            };
            if !func.charged
                || func.arity != args.len()
                || func.lexical != 0
                || func.erased != 0
                || func.delayed != 0
                || !matches!(func.entry, Entry::Code)
                || func.enter(p, id, Some(id), mode) != (0, id)
            {
                return;
            }
            let mut kinds = SmallVec::new();
            for &arg in args {
                let Some(kind @ (Kind::Int | Kind::Real)) = Kind::of(arg) else {
                    return;
                };
                kinds.push(kind);
            }
            self.0.push(Site {
                id,
                kinds,
                pending: WARMUP,
                code: None,
            });
            self.0.last_mut().unwrap()
        };
        if site.pending != 0 {
            site.pending -= 1;
            if site.pending == 0 {
                // Failed attempts stay in the cache too.
                site.code = Code::new(|m| lower::compile(m, p, constants, site));
            }
        }
    }

    #[inline]
    pub(in super::super) fn run(&self, id: u32, args: &mut [Word]) -> Option<Word> {
        let site = self
            .0
            .iter()
            .find(|s| s.code.is_some() && s.matches(id, args))?;
        site.call(args)
    }
}

const MAX_ARGS: usize = 8;
const WARMUP: usize = 128;

struct Site {
    id: u32,
    kinds: SmallVec<[Kind; MAX_ARGS]>,
    pending: usize,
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

    fn call(&self, args: &mut [Word]) -> Option<Word> {
        let ptr = self.code.as_ref()?.pointer()?;
        let mut bank = [0i64; MAX_ARGS];
        for (slot, (&kind, &x)) in bank.iter_mut().zip(self.kinds.iter().zip(args.iter())) {
            *slot = kind.pack(x)?;
        }
        // SAFETY: lower::compile checks the 64-bit ABI and arity. Its
        // only memory accesses are constant offsets in this initialized
        // private bank. The code lives through the call and neither
        // pointer escapes. A zero tag publishes the last full header.
        type Entry = unsafe extern "C" fn(*mut i64) -> i64;
        let run = unsafe { std::mem::transmute::<*const u8, Entry>(ptr) };
        match unsafe { run(bank.as_mut_ptr()) } {
            1 => Some(Kind::Int.unpack(bank[0])),
            2 => Some(Kind::Real.unpack(bank[0])),
            3 => Some(Kind::Bit.unpack(bank[0])),
            _ => {
                for ((arg, &kind), value) in args.iter_mut().zip(&self.kinds).zip(bank) {
                    *arg = kind.unpack(value);
                }
                None
            }
        }
    }
}

#[cfg(test)]
mod tests;
