//! A concrete input selects one return mask and one vector of calls.
//! Bodies may be shared across revisions. Loading checks the image without the
//! inference graph, a declaration environment, or the source parser.
use super::{Base, Instruction, Nominal, Union, cases::Layout, mask::Mask, specialize::Check};
use std::{collections::BTreeMap, sync::Arc};

mod bodies;
mod entries;
#[cfg(all(feature = "syntax", feature = "pdf", not(target_family = "wasm")))]
mod tape;
pub(super) use bodies::BodyTable;
pub(super) use entries::{Entries, RecentCalls};

pub(super) type Layouts = BTreeMap<usize, Arc<Layout>>;
use serde::{Deserialize, Serialize};

pub(super) const KINDS: [Base; 5] = [Base::Int, Base::Bool, Base::Str, Base::Rat, Base::Float];
pub const SWITCH: usize = KINDS.len();
pub const STRIDE: usize = SWITCH + 1;

#[derive(Debug, Serialize, Deserialize)]
pub struct Image {
    pub(super) bodies: BodyTable,
    /// The suffix of private bodies evaluated in order before an entry.
    #[serde(default, skip_serializing_if = "no_initializers")]
    pub(super) initializers: usize,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub(super) layouts: Layouts,
}

#[derive(Debug, Serialize, Deserialize)]
pub(super) struct Body {
    pub code: Vec<Instruction>,
    pub entries: Entries,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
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

fn no_initializers(count: &usize) -> bool {
    *count == 0
}

#[cfg(feature = "syntax")]
impl super::Program {
    /// Only the private, uniquely owned string inputs can change. Validate
    /// the complete window before changing a single instruction.
    pub(crate) fn rebind_text(&mut self, first: usize, values: &[Arc<str>]) -> bool {
        use super::Value;
        let image = &mut self.executable.0;
        if self.relocation.is_some() || first > image.initializers {
            return false;
        }
        let start = image.public() + first;
        if values.len() > image.initializers - first {
            return false;
        }
        let window = start..start + values.len();
        if !window.clone().all(|i| {
            image.bodies.get_mut(i).is_some_and(|b| {
                matches!(
                    b.code.as_slice(),
                    [Instruction::Push(Value::Text(_)), Instruction::Return]
                )
            })
        }) {
            return false;
        }
        for (i, value) in window.zip(values) {
            let body = image.bodies.get_mut(i).expect("private initializer");
            body.code[0] = Instruction::Push(Value::Text(value.clone()));
        }
        true
    }
}

impl Image {
    // Determine the inputs from the actual initializer, after linking.
    // Calls, control flow and reads from any other slot keep the snapshot.
    #[cfg(feature = "syntax")]
    pub(super) fn raw_only(&self, slot: usize, raw: usize) -> bool {
        use Instruction::*;
        self.bodies.get(self.public() + slot).is_some_and(|body| {
            body.code.iter().all(|i| match i {
                Capture(j) => *j == raw,
                Push(_) | Op(_) | Cast(_) | Return => true,
                _ => false,
            })
        })
    }

    // The scalar fragment of Fresh.Effect.ScriptRows.Context.Code. Every
    // initializer ends at a single Return, with no branches or calls.
    #[cfg(all(test, feature = "syntax"))]
    pub(crate) fn scalar_block(&self, slot: usize) -> Option<Vec<String>> {
        use Instruction::*;
        let [body @ .., Return] = self.bodies.get(self.public() + slot)?.code.as_slice() else {
            return None;
        };
        body.iter()
            .map(|op| {
                Some(match op {
                    Push(super::Value::Num(n)) => format!(".lit {}", u64::try_from(n).ok()?),
                    Capture(i) => format!(".read {i}"),
                    Op(super::Op::Add) => ".add".into(),
                    Op(super::Op::Mul) => ".mul".into(),
                    _ => return None,
                })
            })
            .collect()
    }

    #[cfg(all(test, feature = "syntax"))]
    pub(crate) fn index_literal(&self, slot: usize) -> Option<usize> {
        match self.bodies.get(self.public() + slot)?.code.as_slice() {
            [Instruction::Push(super::Value::Num(i)), Instruction::Return] => i.try_into().ok(),
            _ => None,
        }
    }

    #[cfg(all(test, feature = "syntax"))]
    pub(crate) fn addition_operand(&self, slot: usize, left: usize) -> Option<usize> {
        use Instruction::*;
        let code = &self.bodies.get(self.public() + slot)?.code;
        let mut reads = code.windows(3).filter_map(|w| match w {
            [Capture(a), Capture(b), Op(super::Op::Add)] if *a == left => Some(*b),
            _ => None,
        });
        let b = reads.next()?;
        reads.next().is_none().then_some(b)
    }

    /// Read only closed literal formatting in the sequence certificate.
    /// A capture must come from a preceding Eval, never an arm's payload.
    #[cfg(all(test, feature = "syntax"))]
    pub(crate) fn sequence_text(
        &self,
        slot: usize,
        values: &BTreeMap<usize, String>,
    ) -> Option<String> {
        use super::{Op as Binary, Value};
        use Instruction::*;
        match self.bodies.get(self.public() + slot)?.code.as_slice() {
            [Push(Value::Text(s)), Return] => Some(s.to_string()),
            [Capture(i), Return] => values.get(i).cloned(),
            [Push(Value::Num(n)), Display, Return] => Some(n.to_string()),
            [Capture(i), Push(Value::Text(s)), Op(Binary::Append), Return] => {
                Some(format!("{}{s}", values.get(i)?))
            }
            _ => None,
        }
    }

    pub(super) fn public(&self) -> usize {
        self.bodies.len() - self.initializers
    }

    pub(super) fn public_body(&self, i: usize) -> Option<&Body> {
        (i < self.public()).then(|| &self.bodies[i])
    }

    pub fn entries(&self) -> impl Iterator<Item = (usize, &Entry)> {
        self.bodies
            .iter()
            .enumerate()
            .flat_map(|(i, b)| b.entries.indexed().map(move |(a, e)| (STRIDE * i + a, e)))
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
            if col.canonical().unique().is_none() && *col != Union::NEVER {
                result.push_str(&format!("({col})"));
            } else {
                result.push_str(&col.to_string());
            }
        }
        Some(result)
    }

    /// Check all transitive reads before publishing a loaded image.
    /// Each body is visited once, at its earliest possible use. Calls
    /// can only enter public bodies. See Capture.sweep_exact.
    pub(super) fn ordered(&self) -> Result<(), LinkError> {
        check_order(self.bodies.len(), self.initializers, |i, ready, todo| {
            let body = &self.bodies[i];
            if i >= self.public() && !body.entries.only_boolean() {
                return false;
            }
            for e in body.entries.stored().iter().flatten() {
                todo.extend(e.calls.iter().map(|op| op / STRIDE));
            }
            available(&body.code, ready)
        })
    }
}

pub(super) fn available(code: &[Instruction], ready: usize) -> bool {
    code.iter().all(|op| match op {
        Instruction::Capture(n) => *n < ready,
        Instruction::CapturedIndex(span) => span.fits(ready),
        _ => true,
    })
}

// The resolved graph and the serialized image must use exactly the
// same readiness frontier. Traversal starts at the first initializer.
// Only public callees are valid, even for edges already visited.
pub(super) fn check_order(
    bodies: usize,
    initializers: usize,
    mut visit: impl FnMut(usize, usize, &mut Vec<usize>) -> bool,
) -> Result<(), LinkError> {
    if initializers == 0 {
        return Ok(());
    }
    let bad = |function| LinkError {
        function,
        input: Base::Bool,
    };
    if initializers >= bodies {
        return Err(bad(0));
    }
    let first = bodies - initializers;
    // Each initializer is a root exactly once and can never be a
    // callee, so only the public prefix needs visited bits. Validate
    // every target before indexing that prefix, even on a repeated call.
    let mut seen = vec![false; first];
    let mut todo = Vec::new();
    let mut expand = |i, ready, todo: &mut Vec<usize>| {
        let start = todo.len();
        if !visit(i, ready, todo) || todo[start..].iter().any(|&to| to >= first) {
            return Err(bad(i));
        }
        Ok(())
    };
    for ready in 0..initializers {
        expand(first + ready, ready, &mut todo)?;
        while let Some(i) = todo.pop() {
            if !std::mem::replace(&mut seen[i], true) {
                expand(i, ready, &mut todo)?;
            }
        }
    }
    Ok(())
}

impl Image {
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
        self.ordered()?;
        let mut check = Check::default();
        check.globals.reserve(self.initializers);
        for body in self.bodies.iter().skip(self.public()) {
            check.globals.push(
                body.entries[Base::Bool as usize]
                    .as_ref()
                    .expect("validated initializer")
                    .mask(),
            );
        }
        for (function, body) in self.bodies.iter().enumerate() {
            for (index, e) in body.entries.indexed() {
                let input = KINDS[index];
                let mut used = 0;
                let out = check.scan::<true>(&self.layouts, &body.code, input, |slot, arg| {
                    if slot != used {
                        return None;
                    }
                    used += 1;
                    self.result(*e.calls.get(slot)?, arg)
                });
                if !e.valid(&self.layouts)
                    || used != e.calls.len()
                    || !out.is_some_and(|out| out.subset(&e.mask()))
                {
                    return Err(LinkError { function, input });
                }
            }
        }
        Ok(Executable(self))
    }

    fn result(&self, op: usize, arg: Union) -> Option<Mask> {
        let body = self.public_body(op / STRIDE)?;
        let tag = op % STRIDE;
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

#[cfg(test)]
mod readiness {
    use super::*;

    #[test]
    fn public_worklist_visits_the_same_bodies_and_finds_the_same_first_failure() {
        // Every directed graph with two public bodies and two initializers,
        // including cycles, shared descendants and illegal private calls.
        for graph in 0..=u16::MAX {
            let edges = |i: usize| (0..4).filter(move |&j| graph & (1 << (4 * i + j)) != 0);
            let mut expected = Vec::new();
            let mut seen = [false; 4];
            let mut failure = None;
            'roots: for ready in 0..2 {
                let mut todo = vec![2 + ready];
                while let Some(i) = todo.pop() {
                    if std::mem::replace(&mut seen[i], true) {
                        continue;
                    }
                    expected.push((i, ready));
                    for j in edges(i) {
                        if j >= 2 {
                            failure = Some(LinkError {
                                function: i,
                                input: Base::Bool,
                            });
                            break 'roots;
                        }
                        todo.push(j);
                    }
                }
            }
            let mut got = Vec::new();
            let result = check_order(4, 2, |i, ready, todo| {
                got.push((i, ready));
                todo.extend(edges(i));
                true
            });
            assert_eq!((got, result.err()), (expected, failure), "graph {graph}");
        }
    }
}
