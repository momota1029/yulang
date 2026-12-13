//! A concrete input selects one return mask and one vector of calls.
//! Bodies and literals are shared. Loading checks the image without the
//! inference graph, a declaration environment, or the source parser.
use super::{Base, Instruction, Union, specialize::Check};
use serde::{Deserialize, Serialize};

pub(super) const KINDS: [Base; 3] = [Base::Int, Base::Bool, Base::Str];
pub(super) const SWITCH: usize = 3;

#[derive(Debug, Serialize, Deserialize)]
pub struct Image {
    pub(super) bodies: Vec<Body>,
}

#[derive(Debug, Serialize, Deserialize)]
pub(super) struct Body {
    pub code: Vec<Instruction>,
    pub entries: [Option<Entry>; 3],
}

#[derive(Debug, Serialize, Deserialize)]
pub struct Entry {
    pub returns: Union,
    pub calls: Vec<usize>,
}

#[derive(Debug)]
pub struct Executable(pub(super) Image);

#[derive(Debug, PartialEq, Eq)]
pub struct LinkError {
    pub function: usize,
    pub input: Base,
}

impl Image {
    pub fn entries(&self) -> impl Iterator<Item = (usize, &Entry)> {
        self.bodies.iter().enumerate().flat_map(|(i, b)| {
            b.entries
                .iter()
                .enumerate()
                .filter_map(move |(a, e)| Some((4 * i + a, e.as_ref()?)))
        })
    }

    pub fn entry(&self, i: usize, a: Base) -> Option<&Entry> {
        self.bodies.get(i)?.entries[a as usize].as_ref()
    }

    pub fn link(self) -> Result<Executable, LinkError> {
        let mut check = Check::default();
        for (pc, e) in self.entries() {
            let function = pc / 4;
            let input = KINDS[pc % 4];
            let mut used = 0;
            let out = check.scan::<true>(&self.bodies[function].code, input, |slot, arg| {
                if slot != used {
                    return None;
                }
                used += 1;
                self.result(*e.calls.get(slot)?, arg)
            });
            if !e.returns.subset(Union::ALL)
                || used != e.calls.len()
                || !out.is_some_and(|out| out.subset(e.returns))
            {
                return Err(LinkError { function, input });
            }
        }
        Ok(Executable(self))
    }

    fn result(&self, op: usize, arg: Union) -> Option<Union> {
        let body = self.bodies.get(op / 4)?;
        let tag = op % 4;
        if tag != SWITCH {
            if !arg.subset(Union::atom(KINDS[tag])) {
                return None;
            }
            return Some(body.entries[tag].as_ref()?.returns);
        }
        let mut out = Union::NEVER;
        for k in KINDS {
            if arg.contains(k) {
                out = out.join(body.entries[k as usize].as_ref()?.returns);
            }
        }
        Some(out)
    }
}
