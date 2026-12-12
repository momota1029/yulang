//! Freeze method choices in erased function bodies. The type checker
//! supplies the resolution plan and the interning of argument types.
//! A draft contains at most two unresolved calls.

use std::collections::HashMap;

use serde::Deserialize;

use super::{Code, Entry, Image, Instr, Operand};

/// The caller comes from the enclosing declaration. All remaining
/// fields participate in matching, including the intermediate slot.
#[derive(Clone, Debug, Deserialize, PartialEq, Eq, Hash)]
pub struct Dot {
    pub producer: u64,
    pub key: String,
    pub argument_type: u64,
    pub slot: u64,
}

#[derive(Debug, Deserialize)]
pub enum Part {
    Ready(Instr),
    Pending(Dot, Operand),
}

#[derive(Debug, Deserialize)]
pub enum Draft {
    One(Part),
    IfZero(Part, Part),
}

#[derive(Debug, Deserialize)]
pub struct Pick {
    pub caller: u64,
    pub dot: Dot,
    pub target: u64,
}

#[derive(Debug, PartialEq, Eq)]
pub struct Unresolved {
    pub caller: u64,
    pub dot: Dot,
}

/// The first exact choice wins, even when several identical sites
/// share one selection. Linking the resulting image checks all targets.
pub fn assemble(
    drafts: Vec<(u64, Draft)>,
    plan: Vec<Pick>,
    entries: Vec<Entry>,
) -> Result<Image, Unresolved> {
    let mut targets = HashMap::with_capacity(plan.len());
    for pick in plan {
        targets
            .entry((pick.caller, pick.dot))
            .or_insert(pick.target);
    }

    let mut code = Vec::with_capacity(drafts.len());
    for (caller, draft) in drafts {
        let finish = |part| match part {
            Part::Ready(instr) => Ok(instr),
            Part::Pending(dot, operand) => {
                let site = (caller, dot);
                match targets.get(&site) {
                    Some(&target) => Ok(Instr::Chain(site.1.producer, target, operand)),
                    None => Err(Unresolved {
                        caller,
                        dot: site.1,
                    }),
                }
            }
        };
        let body = match draft {
            Draft::One(a) => Code::One(finish(a)?),
            Draft::IfZero(a, b) => Code::IfZero(finish(a)?, finish(b)?),
        };
        code.push((caller, body));
    }
    Ok(Image { code, entries })
}
