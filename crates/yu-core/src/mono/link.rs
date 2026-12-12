use std::collections::HashMap;

use super::{Arm, Block, Code, Entry, Export, Instr, Jump, LinkError, Program, Scalar};

impl Program {
    /// Resolve all references, including both arms of every conditional.
    /// Multiple entries can export the same function.
    pub fn link(code: Vec<(u64, Code)>, entries: Vec<Entry>) -> Result<Self, LinkError> {
        let mut labels = HashMap::with_capacity(code.len());
        for (pc, &(label, _)) in code.iter().enumerate() {
            if labels.insert(label, pc).is_some() {
                return Err(LinkError::DuplicateLabel(label));
            }
        }

        let code = code
            .into_iter()
            .map(|(caller, body)| link_body(&labels, caller, body))
            .collect::<Result<_, _>>()?;
        let entries = entries
            .into_iter()
            .enumerate()
            .map(|(index, entry)| link_entry(&labels, index, entry))
            .collect::<Result<_, _>>()?;
        Ok(Self { code, entries })
    }
}

fn link_body(labels: &HashMap<u64, usize>, caller: u64, body: Code) -> Result<Block, LinkError> {
    let pc = |target| {
        labels
            .get(&target)
            .copied()
            .ok_or(LinkError::MissingLabel { caller, target })
    };
    let arm = |instr| -> Result<Arm, LinkError> {
        let (operand, jump) = match instr {
            Instr::Ret(x) => (x, Jump::Ret),
            Instr::Call(i, x) => (x, Jump::Call(pc(i)?)),
            Instr::Chain(i, j, x) => (x, Jump::Chain(pc(i)?, pc(j)?)),
        };
        Ok(Arm { operand, jump })
    };
    Ok(match body {
        Code::One(a) => Block::One(arm(a)?),
        Code::IfZero(yes, no) => Block::IfZero(arm(yes)?, arm(no)?),
    })
}

fn link_entry(
    labels: &HashMap<u64, usize>,
    entry: usize,
    signature: Entry,
) -> Result<Export, LinkError> {
    use Scalar::{Bool, Int};

    let (target, input, output) = match signature {
        Entry::IntInt(i) => (i, Int, Int),
        Entry::IntBool(i) => (i, Int, Bool),
        Entry::BoolInt(i) => (i, Bool, Int),
        Entry::BoolBool(i) => (i, Bool, Bool),
    };
    let pc = labels
        .get(&target)
        .copied()
        .ok_or(LinkError::MissingEntry { entry, target })?;
    Ok(Export { pc, input, output })
}
