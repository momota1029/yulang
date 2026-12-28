// The bundled image is local to the native binary. See packed::restore.
// Each definition's index is its position among the definitions, ignoring
// references. Only the definitions referenced in the final tape need slots.
pub(super) enum Step {
    Token(u16, u32),
    Node(u16, u32),
    Reference(u32),
}

pub(super) fn encode(steps: Vec<Step>, definitions: usize) -> Vec<u8> {
    // Mark after the builder has folded repeated subtrees. References
    // inside a subtree replaced by one reference no longer count.
    let mut slots = vec![None; definitions];
    for step in &steps {
        if let Step::Reference(id) = step {
            slots[*id as usize] = Some(0u32);
        }
    }

    let mut out = Vec::with_capacity(8 + steps.len() * 2);
    out.resize(8, 0);
    let (mut depth, mut peak) = (0usize, 0usize);
    let (mut defined, mut shared) = (0usize, 0u32);
    for step in steps {
        let (tag, n) = match step {
            Step::Reference(id) => {
                assert!((id as usize) < defined);
                (0, slots[id as usize].unwrap())
            }
            Step::Token(kind, bytes) => (0x8000 | (kind << 4), bytes),
            Step::Node(kind, count) => {
                depth = depth.checked_sub(count as usize).unwrap();
                (0xc000 | (kind << 4), count)
            }
        };
        let (prefix, limit) = if tag == 0 {
            (0, 0x7fff)
        } else {
            let slot = &mut slots[defined];
            defined += 1;
            let marked = slot.is_some();
            if marked {
                *slot = Some(shared);
                shared += 1;
            }
            (tag | (u16::from(marked) << 3), 7)
        };
        // Keep ten bits of syntax kind. Large references and lengths
        // escape to another word and, if necessary, to a full u32.
        out.extend((prefix | n.min(limit) as u16).to_le_bytes());
        if n >= limit {
            out.extend((n.min(0xffff) as u16).to_le_bytes());
            if n >= 0xffff {
                out.extend(n.to_le_bytes());
            }
        }
        depth += 1;
        peak = peak.max(depth);
    }
    assert!(depth == 1 && defined == definitions);
    out[..4].copy_from_slice(&shared.to_le_bytes());
    out[4..8].copy_from_slice(&u32::try_from(peak).unwrap().to_le_bytes());
    out
}
