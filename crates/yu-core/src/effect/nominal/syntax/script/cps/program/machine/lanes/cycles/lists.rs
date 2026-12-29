//! A frequently entered, closed function with one visible integer list.
//! Neither an element nor a suffix reference may escape in its result.
use super::*;

const LIMIT: usize = 256;
const RETRIES: u8 = 8;
const STEP: usize = 3;
pub(super) const EXHAUSTED: i64 = 4;
// Never an address. Only a tail scan can request another window.
const MORE: i64 = -1;
// Original input and pending parents never share a word.
const INPUT: usize = HEADER + FRAMES * FRAME;

#[derive(Default)]
pub(in super::super::super) struct Cache(Vec<Site>, Vec<i64>, Option<Root>);

// One key for the most recent outer search. No heap values, pointers
// or computed answers are retained. The program fixes each arity.
#[derive(PartialEq)]
struct Root {
    id: u32,
    remaining: usize,
    list: usize,
    scalars: [i64; MAX_ARGS],
}

impl Root {
    fn new(id: u32, remaining: usize, args: &[V]) -> Option<Self> {
        let mut scalars = [0; MAX_ARGS];
        let mut list = None;
        for (i, x) in args.iter().enumerate() {
            let slot = scalars.get_mut(i)?;
            match x {
                V::Small(v) => *slot = *v,
                V::Empty if list.is_none() => list = Some(i),
                V::List(skip, xs) if list.is_none() && xs.len() == *skip as usize => list = Some(i),
                _ => return None,
            }
        }
        Some(Self {
            id,
            remaining,
            list: list?,
            scalars,
        })
    }
}

struct Site {
    id: u32,
    list: usize,
    pending: usize,
    // A large tree may exceed the bounded worker even when its
    // children fit. Retry below previous failures in this descent.
    max_remaining: usize,
    retries: u8,
    code: Option<Code>,
}

impl<const TRACE: bool> Machine<'_, TRACE> {
    // A tree needs its entry depth. A tail scan waits for strict
    // to install the first suffix. The ordinary arguments stay live.
    pub(in super::super::super) fn list_cycle(&mut self, tree: bool) -> Run<()> {
        let [V::Function(id), args @ ..] = &self.regs[self.base..] else {
            return Ok(());
        };
        let Some(frame) = self.calls.last() else {
            return Ok(());
        };
        let fun = &self.p.functions[*id as usize];
        if frame.root != *id || frame.local.1 != 0 || fun.pc != self.pc || tree != nested(fun) {
            return Ok(());
        }
        let cycles = &mut self.lanes.get_or_insert_with(Default::default).lists;
        let parent = self.calls.iter().rev().nth(1).map(|f| f.root);
        if tree {
            if parent != Some(*id) {
                cycles.restart(*id, self.depth - self.used, args);
            }
        } else if let Some(parent) = parent
            && parent != *id
            && cycles.defer(parent, args)
        {
            return Ok(());
        }
        if let Some(result) =
            cycles.list(self.p, &self.constants, *id, self.depth - self.used, args)
        {
            return self.returned(result);
        }
        Ok(())
    }
}

impl Cache {
    pub(in super::super::super) fn ready(&self, id: u32) -> bool {
        self.0.iter().any(|s| s.id == id && s.code.is_some())
    }

    // A search with the same empty spine, scalar parameters and
    // depth can skip a few levels that exhausted the worker last
    // time. Replaying a deep cutoff can leave most shorter branches
    // in the interpreter. No guard failure restores code.
    fn restart(&mut self, id: u32, remaining: usize, args: &[V]) {
        let next = Root::new(id, remaining, args);
        let same = next.is_some() && self.2 == next;
        self.2 = next;
        for s in &mut self.0 {
            if s.id == id {
                if !same || remaining.saturating_sub(s.max_remaining) > 2 * STEP {
                    s.max_remaining = usize::MAX;
                }
                s.retries = RETRIES;
            }
        }
    }

    // A pending outer search can include this short scan in its
    // own body. Leave long scans and ready first suffixes alone.
    fn defer(&self, parent: u32, args: &[V]) -> bool {
        self.0.iter().any(|s| s.id == parent && s.pending != 0)
            && args
                .iter()
                .any(|x| matches!(x,V::List(skip,xs) if *skip>=4 && xs.len()<=32))
    }

    fn list(
        &mut self,
        p: &Program,
        constants: &[V],
        id: u32,
        remaining: usize,
        args: &[V],
    ) -> Option<V> {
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
                || !closed(fun)
            {
                return None;
            }
            let i = self.0.len();
            self.0.push(Site {
                id,
                list,
                pending: warmup(fun),
                max_remaining: usize::MAX,
                retries: RETRIES,
                code: None,
            });
            i
        };
        let nested = nested(fun);
        let site = &mut self.0[index];
        if remaining > site.max_remaining {
            return None;
        }
        if site.pending != 0 {
            site.pending -= 1;
            if site.pending != 0 {
                return None;
            }
            site.code = Code::new(|m| lower::list(m, p, constants, id, list, nested));
        }
        let ptr = site.code.as_ref()?.pointer()?;
        let bank = &mut self.1;
        let start = if nested { INPUT } else { MAX_ARGS };
        let words = start + 2 * LIMIT;
        if bank.len() < words {
            bank.resize(words, 0);
        }
        if nested {
            bank[MAX_ARGS] = remaining.min(FRAMES) as i64;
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
        // Nested calls pack the entire input above their checked stack.
        // A new pair occupies two private words of the pending parent.
        // Neither the pair nor an input reference can escape the call.
        type Worker = unsafe extern "C" fn(*mut i64) -> i64;
        let run = unsafe { std::mem::transmute::<*const u8, Worker>(ptr) };
        let mut at = 0;
        loop {
            let Some(link) = pack(&args[list], bank, start, &mut at) else {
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
                0 if !nested && bank[list] == MORE => continue,
                // Only exhaustion permits another attempt. The original
                // arguments still own the whole tree. A deeper entry
                // gets fresh fuel and a freshly initialized stack.
                EXHAUSTED if nested && remaining > 0 && site.retries != 0 => {
                    // SearchGate.descends. Nearby calls can still
                    // include most of the same oversized subtree.
                    site.max_remaining = remaining.saturating_sub(STEP);
                    site.retries -= 1;
                    return None;
                }
                _ => {
                    site.code = None;
                    return None;
                }
            }
        }
    }
}

pub(super) fn closed(fun: &Function) -> bool {
    fun.charged
        && fun.lexical == 0
        && fun.erased == 0
        && fun.delayed == 0
        && matches!(fun.entry, Entry::Code)
}

fn warmup(fun: &Function) -> usize {
    // Materializing a private call stack and inlining a second
    // function take more work than compiling a simple list scan.
    if nested(fun) { 4 * WARMUP } else { WARMUP }
}

fn nested(fun: &Function) -> bool {
    matches!(fun.depth,Depth::Open(edge) if edge.invoke) || matches!(fun.depth, Depth::Shared)
}

// Spine.split, Spine.bounds and Spine.progress. A positive reference
// is the byte offset just after a pair (head, older reference).
fn pack(arg: &V, bank: &mut [i64], start: usize, at: &mut usize) -> Option<i64> {
    if arg.mobile() {
        return None;
    }
    let mut next = start;
    if let V::List(0, seq) = arg
        && let value::Sequence::One(V::Small(n), _) = &**seq
    {
        bank[next] = *n;
        bank[next + 1] = 0;
        return Some((8 * (next + 2)) as i64);
    }
    let (src, n) = Source::from(arg)?;
    if n > MAX_CELLS || start == INPUT && n > LIMIT {
        return None;
    }
    // A short-circuit test may finish after the very first pair.
    // Grow geometrically, keeping the same bounded scratch space.
    let room = if start == INPUT {
        LIMIT
    } else {
        (8 + 3 * *at).min(LIMIT)
    };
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
