//! A frequently entered, closed function with one visible integer list.
//! Neither an element nor a suffix reference may escape in its result.
use super::*;

const LIMIT: usize = 256;
// Never an address. Only a tail scan can request another window.
const MORE: i64 = -1;
const WORDS: usize = MAX_ARGS + LIMIT * 2;

#[derive(Default)]
pub(in super::super::super) struct Cache(Vec<Site>, Vec<i64>);

struct Site {
    id: u32,
    list: usize,
    pending: usize,
    code: Option<Code>,
}

impl<const TRACE: bool> Machine<'_, TRACE> {
    // A strict tail transfer installed its new arguments. The
    // machine still owns the entire window if lowering declines.
    pub(in super::super::super) fn list_cycle(&mut self) -> Run<()> {
        let [V::Function(id), args @ ..] = &self.regs[self.base..] else {
            return Ok(());
        };
        let Some(frame) = self.calls.last() else {
            return Ok(());
        };
        let fun = &self.p.functions[*id as usize];
        if frame.root != *id || frame.local.1 != 0 || fun.pc != self.pc {
            return Ok(());
        }
        let cycles = &mut self.lanes.get_or_insert_with(Default::default).lists;
        if let Some(result) = cycles.list(self.p, &self.constants, *id, args) {
            return self.returned(result);
        }
        Ok(())
    }
}

impl Cache {
    pub(in super::super::super) fn ready(&self, id: u32) -> bool {
        self.0.iter().any(|s| s.id == id && s.code.is_some())
    }

    fn list(&mut self, p: &Program, constants: &[V], id: u32, args: &[V]) -> Option<V> {
        let fun = &p.functions[id as usize];
        if !(1..=MAX_ARGS).contains(&args.len()) || fun.arity != args.len() {
            return None;
        }
        let list = args
            .iter()
            .position(|x| matches!(x, V::Empty | V::List(..)))?;
        let index = if let Some(i) = self.0.iter().position(|s| s.id == id && s.list == list) {
            i
        } else {
            if self.0.len() == 8
                || args
                    .iter()
                    .enumerate()
                    .any(|(i, x)| i != list && !matches!(x, V::Small(_)))
                || !fun.charged
                || fun.lexical != 0
                || fun.erased != 0
                || fun.delayed != 0
                || !matches!(fun.entry, Entry::Code)
            {
                return None;
            }
            let i = self.0.len();
            self.0.push(Site {
                id,
                list,
                pending: WARMUP,
                code: None,
            });
            i
        };
        let site = &mut self.0[index];
        if site.pending != 0 {
            site.pending -= 1;
            if site.pending != 0 {
                return None;
            }
            site.code = Code::new(|m| lower::list(m, p, constants, id, list));
        }
        let ptr = site.code.as_ref()?.pointer()?;
        let bank = &mut self.1;
        if bank.len() < WORDS {
            bank.resize(WORDS, 0);
        }
        for (i, arg) in args.iter().enumerate() {
            if i != list {
                let V::Small(n) = arg else { return None };
                bank[i] = *n;
            }
        }
        // SAFETY: the opaque 64-bit entry cannot retain its unique bank.
        // Each positive list reference comes from a complete pair or a
        // previously checked tail. Zero and MORE never reach a load.
        // Refill overwrites old pairs only at a header with no remaining
        // reference to them. All other header parameters are scalars.
        type Worker = unsafe extern "C" fn(*mut i64) -> i64;
        let run = unsafe { std::mem::transmute::<*const u8, Worker>(ptr) };
        let mut at = 0;
        loop {
            let Some(link) = pack(&args[list], bank, &mut at) else {
                // A late mismatch must not replay a long prefix at
                // every subsequent tail call in the ordinary machine.
                if at != 0 {
                    site.code = None;
                }
                return None;
            };
            bank[list] = link;
            match unsafe { run(bank.as_mut_ptr()) } {
                1 => return Some(V::Small(bank[0])),
                3 => return Some(V::Bit(bank[0] != 0)),
                // Spine.reload. The saved header, not a temporary, must
                // point exactly to the first unread element.
                0 if bank[list] == MORE => continue,
                _ => {
                    site.code = None;
                    return None;
                }
            }
        }
    }
}

// Spine.split, Spine.bounds and Spine.progress. A positive reference
// is the byte offset just after a pair (head, older reference).
fn pack(arg: &V, bank: &mut [i64], at: &mut usize) -> Option<i64> {
    if arg.mobile() {
        return None;
    }
    let mut next = MAX_ARGS;
    if let V::List(0, seq) = arg
        && let value::Sequence::One(V::Small(n), _) = &**seq
    {
        bank[next] = *n;
        bank[next + 1] = 0;
        return Some((8 * (next + 2)) as i64);
    }
    let (src, n) = Source::from(arg)?;
    if n > MAX_CELLS {
        return None;
    }
    // A short-circuit test may finish after the very first pair.
    // Grow geometrically, keeping the same bounded scratch space.
    let room = (8 + 3 * *at).min(LIMIT);
    let end = n.min(*at + room);
    let mut last = if end == n { 0 } else { MORE };
    for i in (*at..end).rev() {
        let Word::Int(x) = src.word(i)? else {
            return None;
        };
        bank[next] = x;
        bank[next + 1] = last;
        next += 2;
        last = (8 * next) as i64;
    }
    *at = end;
    Some(last)
}

#[cfg(test)]
mod tests;
