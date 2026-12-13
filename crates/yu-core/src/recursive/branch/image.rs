//! A concrete input selects one return mask and one vector of calls.
//! Bodies and literals are shared. Loading checks the image without the
//! inference graph, a declaration environment, or the source parser.
use super::{Base, Instruction, Nominal, Union, cases::Layout, mask::Mask, specialize::Check};
use std::{collections::BTreeMap, sync::Arc};

pub(super) type Layouts = BTreeMap<usize, Arc<Layout>>;
use serde::{Deserialize, Serialize};

pub(super) const KINDS: [Base; 3] = [Base::Int, Base::Bool, Base::Str];
pub(super) const SWITCH: usize = 3;

#[derive(Debug, Serialize, Deserialize)]
pub struct Image {
    pub(super) bodies: Vec<Body>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub(super) layouts: Layouts,
}

#[derive(Debug, Serialize, Deserialize)]
pub(super) struct Body {
    pub code: Vec<Instruction>,
    pub entries: [Option<Entry>; 3],
}

#[derive(Debug, Serialize, Deserialize)]
pub struct Entry {
    /// Scalar part of the result. A tagged entry uses nominal instead.
    pub returns: Union,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub nominal: Option<Nominal>,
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

    pub fn layout(&self, owner: usize) -> Option<&Layout> {
        self.layouts.get(&owner).map(AsRef::as_ref)
    }

    pub fn result_type(&self, i: usize, a: Base) -> Option<String> {
        let e = self.entry(i, a)?;
        self.format_result(e.returns, e.nominal.as_ref())
    }

    pub(super) fn format_result(&self, scalar: Union, nominal: Option<&Nominal>) -> Option<String> {
        let Some(n) = nominal else {
            return Some(scalar.to_string());
        };
        let layout = self.layout(n.owner)?;
        let mut result = layout.name.clone();
        for col in n.columns.get(1..)? {
            result.push(' ');
            if col.unique().is_none() && *col != Union::NEVER {
                result.push_str(&format!("({col})"));
            } else {
                result.push_str(&col.to_string());
            }
        }
        Some(result)
    }

    pub fn link(self) -> Result<Executable, LinkError> {
        if self
            .layouts
            .iter()
            .any(|(&id, d)| d.owner != id || !d.valid())
        {
            return Err(LinkError {
                function: 0,
                input: Base::Bool,
            });
        }
        let mut check = Check::default();
        for (pc, e) in self.entries() {
            let function = pc / 4;
            let input = KINDS[pc % 4];
            let mut used = 0;
            let out = check.scan::<true>(
                &self.layouts,
                &self.bodies[function].code,
                input,
                |slot, arg| {
                    if slot != used {
                        return None;
                    }
                    used += 1;
                    self.result(*e.calls.get(slot)?, arg)
                },
            );
            if !e.valid(&self.layouts)
                || used != e.calls.len()
                || !out.is_some_and(|out| out.subset(&e.mask()))
            {
                return Err(LinkError { function, input });
            }
        }
        Ok(Executable(self))
    }

    fn result(&self, op: usize, arg: Union) -> Option<Mask> {
        let body = self.bodies.get(op / 4)?;
        let tag = op % 4;
        if tag != SWITCH {
            if !arg.subset(Union::atom(KINDS[tag])) {
                return None;
            }
            return Some(body.entries[tag].as_ref()?.mask());
        }
        let mut out = Mask::Scalar(Union::NEVER);
        for k in KINDS {
            if arg.contains(k) {
                out.join(&body.entries[k as usize].as_ref()?.mask())?;
            }
        }
        Some(out)
    }
}
