//! Realm source trees carry no names, types or executable state. Only the
//! local parser can admit a tree to the authenticated per-user cache.
use super::{Slot, enabled};
use crate::effect::nominal::syntax::{Node, Prelude, checked_file, prelude::packed, scan_header};
use base64::{Engine, engine::general_purpose::STANDARD};
use std::sync::Arc;

const VERSION: &[u8] = concat!("YUCAST01", env!("YULANG_IMAGE_BUILD")).as_bytes();
const FILE: usize = 256 * 1024;
const BUDGET: usize = 4 * 1024 * 1024;

// The same deterministic limits apply to the publisher and installer.
// A cache miss cannot make a previously valid release too large to ship.
#[derive(Default)]
pub(in super::super::super) struct Batch {
    files: usize,
    source: usize,
    bytes: usize,
}

impl Batch {
    fn admit(&mut self, text: &str) -> bool {
        if text.is_empty()
            || text.len() > FILE
            || self.files >= 1024
            || self.source + text.len() > BUDGET
        {
            return false;
        }
        self.files += 1;
        self.source += text.len();
        true
    }

    pub(in super::super::super) fn pack(&mut self, text: &str) -> Option<String> {
        if !self.admit(text) || self.bytes >= BUDGET {
            return None;
        }
        let tape = packed::tree(&parse(text)?, text);
        let len = base64::encoded_len(tape.len(), true)?;
        if self.bytes + len > BUDGET {
            return None;
        }
        self.bytes += len;
        Some(STANDARD.encode(tape))
    }

    pub(in super::super::super) fn install(
        &mut self,
        text: &str,
        shipped: Option<&str>,
    ) -> Option<()> {
        if !enabled() || !self.admit(text) || self.bytes >= BUDGET {
            return None;
        }
        let slot = Slot::for_syntax(text)?;
        if let Some(data) = slot.read()
            && checked(&data, text).is_some()
        {
            return Some(());
        }
        let tape = if let Some(hint) = shipped {
            if hint.len() > BUDGET - self.bytes {
                return None;
            }
            self.bytes += hint.len();
            let bytes = STANDARD.decode(hint).ok()?;
            // Never feed publisher-controlled lengths or tags to the
            // trusted decoder. The bundle digest alone proves no syntax.
            packed::verify(&parse(text)?, text, &bytes)?;
            bytes
        } else {
            let bytes = packed::tree(&parse(text)?, text);
            self.bytes += bytes.len();
            if self.bytes > BUDGET {
                return None;
            }
            bytes
        };
        let mut data = VERSION.to_vec();
        postcard::to_io(&(text, tape.as_slice()), &mut data).ok()?;
        slot.replace(&data)
    }
}

fn parse(text: &str) -> Option<Node> {
    let source: Arc<str> = text.into();
    let header = Arc::new(scan_header(source.clone()));
    if !header.operators().is_empty() {
        return None;
    }
    let lib = Prelude::standard().ok()?;
    let parsed = checked_file(source, header, lib.syntax.clone()).ok()?;
    let root = Node::new_root(parsed.green().clone());
    // The standard encoder interns children recursively. Bound both its
    // stack and the size of the temporary table on external input.
    let mut depth = 0;
    for (i, event) in root.preorder_with_tokens().enumerate() {
        match event {
            rowan::WalkEvent::Enter(child) => {
                depth += 1;
                if depth > 128 || i >= 512 * 1024 || child.kind() as u16 >= 1024 {
                    return None;
                }
            }
            rowan::WalkEvent::Leave(_) => depth -= 1,
        }
    }
    (root.text() == text).then_some(root)
}

fn checked<'a>(data: &'a [u8], text: &str) -> Option<&'a [u8]> {
    let (old, tape): (&str, &[u8]) = postcard::from_bytes(data.strip_prefix(VERSION)?).ok()?;
    (old == text).then_some(tape)
}

#[cfg(test)]
thread_local! {
    pub(in super::super::super) static RESTORED: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

pub(in super::super::super) fn load(lib: &Prelude, text: &str) -> Option<rowan::GreenNode> {
    if !lib.standard_entry
        || text.len() > FILE
        || !enabled()
        || !Arc::ptr_eq(&lib.syntax, &Prelude::standard().ok()?.syntax)
    {
        return None;
    }
    let data = Slot::for_syntax(text)?.read()?;
    let tree = packed::restore(text, checked(&data, text)?);
    #[cfg(test)]
    RESTORED.set(RESTORED.get() + 1);
    Some(tree)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn published_references_must_match_the_actual_subtree() {
        let source = "pub a = (1, 1)\npub b = (1, 1)\n";
        let root = parse(source).unwrap();
        let bytes = packed::tree(&root, source);
        assert!(u32::from_le_bytes(bytes[..4].try_into().unwrap()) > 0);
        assert!(packed::verify(&root, source, &bytes).is_some());
        assert_eq!(packed::restore(source, &bytes), root.green().into_owned());
        let different = "pub a = (1, 1)\npub b = (2, 1)\n";
        assert!(packed::verify(&parse(different).unwrap(), different, &bytes).is_none());

        for n in 0..bytes.len() {
            assert!(packed::verify(&root, source, &bytes[..n]).is_none());
            let mut changed = bytes.clone();
            changed[n] ^= 0x80;
            if packed::verify(&root, source, &changed).is_some() {
                assert_eq!(packed::restore(source, &changed), root.green().into_owned());
            }
        }
        let mut trailing = bytes.clone();
        trailing.extend([0, 0]);
        assert!(packed::verify(&root, source, &trailing).is_none());
        let mut oversized = bytes;
        oversized[..8].fill(0xff);
        assert!(packed::verify(&root, source, &oversized).is_none());
    }

    #[test]
    fn foreign_syntax_and_invalid_bytes_never_fill_a_local_slot() {
        let lib = Prelude::standard().unwrap();
        let text = "pub value = (1, 2)\n";
        let other = Batch::default().pack("pub value = (1, 1)\n").unwrap();
        for forged in ["not base64", "//////////8=", &other] {
            assert!(Batch::default().install(text, Some(forged)).is_none());
            assert!(load(lib, text).is_none());
        }
    }
}
