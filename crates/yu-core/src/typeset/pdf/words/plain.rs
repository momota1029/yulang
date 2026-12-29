//! Plain TeX's US English patterns for the TeX line breaker. The word
//! scanner and the author's exception dictionary are shared with Yumark.
//! The unmodified hyphen.tex is data only. No TeX input is executed.
use super::{LEFT, MAX_WORD, RIGHT};
use std::sync::OnceLock;

const SOURCE: &str = include_str!("hyphen.tex");
// Longest pattern in the distributed table, including boundary dots.
const LENGTH: usize = 8;
const DOT: usize = 26;

// Measured using the same words in article and amsart. Store only the
// differing results, after left/right minima have been applied.
// See tools/tex-layout/ams_hyphens.py to reproduce the comparison.
pub(super) fn ams_exception(word: &str) -> Option<&'static [u8]> {
    static TERMS: OnceLock<super::Hyphenation> = OnceLock::new();
    TERMS
        .get_or_init(|| {
            super::Hyphenation::new("en", include_str!("amsart.txt"))
                .expect("valid built-in AMS hyphenation exceptions")
        })
        .exceptions
        .as_ref()?
        .get(word)
        .map(Vec::as_slice)
}

#[derive(Default)]
struct Node {
    edges: [u16; 27],
    weights: [u8; LENGTH + 1],
}

fn trie() -> &'static [Node] {
    static NODES: OnceLock<Vec<Node>> = OnceLock::new();
    NODES.get_or_init(|| {
        let mut nodes = vec![Node::default()];
        for pattern in SOURCE
            .lines()
            .skip_while(|s| !s.starts_with("\\patterns{"))
            .skip(1)
            .take_while(|s| *s != "}")
        {
            let mut node = 0;
            let mut length = 0;
            let mut weights = [0; LENGTH + 1];
            for c in pattern.bytes() {
                let edge = match c {
                    b'a'..=b'z' => usize::from(c - b'a'),
                    b'.' => DOT,
                    b'0'..=b'9' => {
                        weights[length] = c - b'0';
                        continue;
                    }
                    _ => unreachable!("unexpected byte in built-in hyphenation patterns"),
                };
                length += 1;
                let mut next = nodes[node].edges[edge];
                if next == 0 {
                    next = u16::try_from(nodes.len()).expect("bounded English pattern trie");
                    nodes[node].edges[edge] = next;
                    nodes.push(Node::default());
                }
                node = usize::from(next);
            }
            nodes[node].weights = weights;
        }
        nodes.shrink_to_fit();
        nodes
    })
}

/// Match overlapping patterns against the lower-case ASCII word with
/// boundary dots. Only the highest weight at each boundary counts.
pub(super) fn points(word: &str, mut emit: impl FnMut(usize)) {
    debug_assert!(word.bytes().all(|c| c.is_ascii_lowercase()));
    debug_assert!((LEFT + RIGHT..=MAX_WORD).contains(&word.len()));
    let nodes = trie();
    let mut letters = [DOT as u8; MAX_WORD + 2];
    for (dst, c) in letters[1..].iter_mut().zip(word.bytes()) {
        *dst = c - b'a';
    }
    let mut weights = [0; MAX_WORD + LENGTH + 2];
    for start in 0..=word.len() + 1 - RIGHT {
        let mut node = 0;
        for &letter in &letters[start..word.len() + 2] {
            node = usize::from(nodes[node].edges[usize::from(letter)]);
            if node == 0 {
                break;
            }
            let digits = &nodes[node].weights;
            for (score, &digit) in weights[start..].iter_mut().zip(digits) {
                *score = (*score).max(digit);
            }
        }
    }
    for at in LEFT..=word.len() - RIGHT {
        if weights[at + 1] % 2 == 1 {
            emit(at);
        }
    }
}

#[test]
fn plain_table_and_shared_exceptions_are_in_sync() {
    assert_eq!(
        SOURCE
            .lines()
            .skip_while(|s| !s.starts_with("\\patterns{"))
            .skip(1)
            .take_while(|s| *s != "}")
            .count(),
        4447
    );
    let exceptions = SOURCE
        .lines()
        .skip_while(|s| !s.starts_with("\\hyphenation{"))
        .skip(1)
        .take_while(|s| *s != "}");
    for item in exceptions {
        let word = item.replace('-', "");
        let mut pieces = item.split('-');
        let mut at = pieces.next().unwrap().len();
        let mut marks = Vec::new();
        for piece in pieces {
            marks.push(at as u8);
            at += piece.len();
        }
        assert_eq!(super::standard_exception(&word), Some(marks.as_slice()));
    }
}
