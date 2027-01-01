//! Check a publisher's sharing decisions against an independent, valid parse.
//! Each subtree occupies a contiguous interval in postorder. Only intervals
//! already matched in full may be referenced. The local parse bounds all
//! allocations, including the stack and the reference table.
use yu_syntax::SyntaxNode;

#[derive(PartialEq)]
enum Part<'a> {
    Token(u16, &'a str),
    Node(u16, usize),
}

pub fn verify(root: &SyntaxNode, source: &str, image: &[u8]) -> Option<()> {
    let mut parts = Vec::new();
    for event in root.preorder_with_tokens() {
        if let rowan::WalkEvent::Leave(item) = event {
            let kind = item.kind() as u16;
            parts.push(match item {
                rowan::NodeOrToken::Token(t) => Part::Token(
                    kind,
                    source.get(std::ops::Range::<usize>::from(t.text_range()))?,
                ),
                rowan::NodeOrToken::Node(n) => Part::Node(kind, n.children_with_tokens().count()),
            });
        }
    }

    let count = u32::from_le_bytes(image.get(..4)?.try_into().ok()?) as usize;
    let depth = u32::from_le_bytes(image.get(4..8)?.try_into().ok()?) as usize;
    let mut words = image[8..].chunks_exact(2);
    if !words.remainder().is_empty() {
        return None;
    }
    let mut table: Vec<&[Part<'_>]> = Vec::new();
    let mut stack: Vec<usize> = Vec::new();
    let mut pos = 0usize;
    let mut peak = 0;
    while words.len() > 0 {
        let (tag, n) = super::instruction(&mut words)?;
        let mut start = pos;
        if tag < 0x8000 {
            let previous = *table.get(n)?;
            pos = pos.checked_add(previous.len())?;
            if parts.get(start..pos)? != previous {
                return None;
            }
        } else {
            let kind = (tag >> 4) & 1023;
            match parts.get(pos)? {
                Part::Token(k, text) if tag < 0xc000 && *k == kind && text.len() == n => {}
                Part::Node(k, size) if tag >= 0xc000 && *k == kind && *size == n => {
                    let first = stack.len().checked_sub(n)?;
                    if n > 0 {
                        start = stack[first];
                        stack.truncate(first);
                    }
                }
                _ => return None,
            }
            pos += 1;
            if tag & 8 != 0 {
                table.push(&parts[start..pos]);
            }
        }
        stack.push(start);
        peak = peak.max(stack.len());
    }
    (pos == parts.len() && stack == [0] && table.len() == count && peak == depth).then_some(())
}
