//! Evaluate block parameters on the taken edge only. A slot defined in
//! the other arm may never have been written in this iteration.
use super::*;

pub(super) fn run(
    plan: &Plan,
    start: i64,
    len: usize,
    inputs: &[i64],
    state: &mut [i64],
) -> Option<Outcome> {
    let mut values = vec![0; plan.nodes.len()];
    let mut carried = Vec::new();
    for (i, node) in plan.nodes.iter().enumerate() {
        match node.op {
            Op::Constant(n) => values[i] = n,
            Op::Input(j) => values[i] = inputs[j],
            Op::State(j) => carried.push((i, j)),
            _ => {}
        }
    }
    for iter in 0..len {
        for &(i, j) in &carried {
            values[i] = state[j];
        }
        let mut pc = 0;
        while pc < plan.nodes.len() {
            let id = pc;
            let node = plan.nodes[pc];
            pc += 1;
            values[id] = match node.op {
                Op::Constant(_) | Op::Input(_) | Op::State(_) | Op::End => continue,
                Op::Index => start + iter as i64,
                Op::Not(x) => values[x] ^ 1,
                Op::If(test, alternate) => {
                    if values[test] == 0 {
                        pc = alternate + 1;
                    }
                    continue;
                }
                Op::Else(end) => {
                    pc = end + 1;
                    continue;
                }
                Op::Phi(test, yes, no) => values[if values[test] != 0 { yes } else { no }],
                Op::Stop {
                    value,
                    count,
                    installs,
                } => {
                    return Some(Outcome::Stopped {
                        iter,
                        count: values[count],
                        value: values[value],
                        installs,
                    });
                }
                Op::Divide(op, a, b) => op.checked(values[a], values[b])?,
                Op::Binary(op, a, b) => {
                    let k = plan.nodes[a].kind;
                    let word = if k == Kind::Real {
                        k.unpack(values[a]).binary(op, k.unpack(values[b]))?
                    } else {
                        Word::whole(values[a], op, values[b])?
                    };
                    Kind::pack(word)?.1
                }
            };
        }
        for (dst, &id) in state.iter_mut().zip(&plan.outputs) {
            *dst = values[id];
        }
    }
    Some(Outcome::Done)
}
