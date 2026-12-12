use num_bigint::BigInt;

use super::{Block, Jump, Operand, Outcome, Program, Scalar, Value};

impl Program {
    /// Evaluate with the call-depth limit of `Fresh.Mono.eval`. A leaf
    /// needs depth one. The two calls in a chain share the same limit.
    /// Invalid entry indices, input types or Boolean results yield `Stuck`.
    pub fn run(&self, entry: usize, input: Value, mut depth: usize) -> Outcome {
        let Some(export) = self.entries.get(entry) else {
            return Outcome::Stuck;
        };
        let mut word = match (&export.input, input) {
            (Scalar::Int, Value::Num(n)) => n,
            (Scalar::Bool, Value::Bit(b)) => BigInt::from(b),
            _ => return Outcome::Stuck,
        };
        let mut pc = export.pc;
        let mut pending = Vec::new();
        while depth > 0 {
            depth -= 1;
            let arm = match &self.code[pc] {
                Block::One(a) => a,
                Block::IfZero(yes, no) => {
                    if word == BigInt::ZERO {
                        yes
                    } else {
                        no
                    }
                }
            };
            match &arm.operand {
                Operand::Input => {}
                Operand::Const(n) => word.clone_from(n),
                Operand::Pred => word -= 1u32,
            }
            match arm.jump {
                Jump::Ret => match pending.pop() {
                    Some(frame) => (pc, depth) = frame,
                    None => return export.output.decode(word),
                },
                Jump::Call(i) => pc = i,
                Jump::Chain(first, second) => {
                    // Both targets run at the parent's depth minus one,
                    // even when the producer takes several nested calls.
                    pending.push((second, depth));
                    pc = first;
                }
            }
        }
        Outcome::Timeout
    }
}

impl Scalar {
    pub(super) fn decode(&self, word: BigInt) -> Outcome {
        match self {
            Self::Int => Outcome::Ok(Value::Num(word)),
            Self::Bool if word == BigInt::ZERO => Outcome::Ok(Value::Bit(false)),
            Self::Bool if word == BigInt::ONE => Outcome::Ok(Value::Bit(true)),
            Self::Bool => Outcome::Stuck,
        }
    }
}
