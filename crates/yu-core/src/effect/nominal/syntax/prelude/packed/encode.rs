use std::collections::HashMap;
use yu_syntax::SyntaxNode;

pub fn tree(root: &SyntaxNode, text: &str) -> Vec<u8> {
    let mut image = Image::default();
    image.node(root, text);
    encode(image.steps, image.seen.len())
}

// Packed syntax is interpreted only after the local compiler has produced or verified it.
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

// Intern exact immutable subtrees once per source. Index by shallow
// keys so even a chain of nested expressions takes one visit per edge.
#[derive(Default)]
struct Image<'a> {
    steps: Vec<Step>,
    seen: HashMap<Part<'a>, u32>,
}

#[derive(PartialEq, Eq, Hash)]
enum Part<'a> {
    Token(u16, &'a str),
    Node(u16, Vec<u32>),
}

impl<'a> Image<'a> {
    fn node(&mut self, node: &SyntaxNode, source: &'a str) -> u32 {
        let mark = self.steps.len();
        let mut children = Vec::new();
        for child in node.children_with_tokens() {
            let id = if let Some(token) = child.as_token() {
                let text = &source[std::ops::Range::<usize>::from(token.text_range())];
                self.intern(self.steps.len(), Part::Token(token.kind() as u16, text))
            } else {
                self.node(child.as_node().unwrap(), source)
            };
            children.push(id);
        }
        self.intern(mark, Part::Node(node.kind() as u16, children))
    }

    fn intern(&mut self, mark: usize, part: Part<'a>) -> u32 {
        if let Some(&id) = self.seen.get(&part) {
            // All children of a repeated node were already defined before
            // its first use. Only references can have been emitted since mark.
            self.steps.truncate(mark);
            self.steps.push(Step::Reference(id));
            return id;
        }
        let step = match &part {
            Part::Token(kind, text) => {
                assert!(*kind < 1024);
                Step::Token(*kind, u32::try_from(text.len()).unwrap())
            }
            Part::Node(kind, children) => {
                assert!(*kind < 1024);
                Step::Node(*kind, u32::try_from(children.len()).unwrap())
            }
        };
        let id = u32::try_from(self.seen.len()).unwrap();
        self.seen.insert(part, id);
        self.steps.push(step);
        id
    }
}
