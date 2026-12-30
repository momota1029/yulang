//! Combine consecutive tests on one scrutinee and the immediate
//! destructuring of its payload. Alternative guards and later field
//! accesses remain in their original blocks.
use super::*;

#[derive(Clone, Copy)]
pub(super) struct Alternative {
    pub key: u32,
    pub payload: Option<u16>,
    pub unpack: Option<(u16, u16)>,
    pub next: usize,
    pub miss: usize,
}

pub(super) fn alternatives(t: &Template, x: Name, mut pc: usize) -> Vec<Alternative> {
    let mut out = Vec::new();
    while let Some(&Step::Case(test, key, payload, miss)) = t.code.get(pc) {
        if test != x || miss <= pc || out.len() == 8 {
            break;
        }
        let unpack = match t.code.get(pc + 1) {
            Some(&Step::Unpack(Name(i), dst, n)) if Some(i) == payload => Some((dst, n)),
            _ => None,
        };
        let next = pc + 1 + usize::from(unpack.is_some());
        out.push(Alternative {
            key,
            payload,
            unpack,
            next,
            miss,
        });
        pc = miss;
    }
    out
}
