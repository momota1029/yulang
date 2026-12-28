//! Bookmarks follow the final page and position of the heading. A sparse
//! depth sequence is legal (e.g. a starred subsection after a chapter).
use super::{Paragraph, Point, XyzDestination};
use krilla::outline::{Outline, OutlineNode};

#[derive(Clone, PartialEq)]
pub(super) struct Bookmark {
    pub level: i8,
    pub title: Option<String>,
    pub open: bool,
}

impl Paragraph {
    /// Mark this paragraph as a PDF outline entry. A standalone heading
    /// uses all of its styled runs. A run-in title excludes the following text.
    pub fn bookmark(&mut self, level: i8, title: Option<String>, open: bool) {
        self.bookmarks.clear();
        self.add_bookmark(level, title, open);
    }

    /// Several independent outline entries can lead to the same paragraph.
    pub fn add_bookmark(&mut self, level: i8, title: Option<String>, open: bool) {
        self.bookmarks.push(Bookmark { level, title, open });
    }
}

#[derive(Default)]
struct Tree {
    roots: Outline,
    stack: Vec<(i8, OutlineNode)>,
}

impl Tree {
    fn close(&mut self, level: i8) {
        while self.stack.last().is_some_and(|(at, _)| *at >= level) {
            let (_, child) = self.stack.pop().unwrap();
            if let Some((_, parent)) = self.stack.last_mut() {
                parent.push_child(child);
            } else {
                self.roots.push_child(child);
            }
        }
    }

    fn push(&mut self, level: i8, node: OutlineNode) {
        self.close(level);
        self.stack.push((level, node));
    }
}

pub(super) fn build(
    paragraphs: &[Paragraph],
    destinations: &[Option<(usize, Point)>],
    physical: impl Fn(usize) -> std::ops::Range<usize>,
) -> Option<Outline> {
    let mut tree = Tree::default();
    for (p, dest) in paragraphs.iter().zip(destinations) {
        let Some((page, point)) = dest.filter(|_| !p.bookmarks.is_empty()) else {
            continue;
        };
        let Some(first) = physical(page).next() else {
            continue;
        };
        for b in &p.bookmarks {
            let title = b
                .title
                .as_deref()
                .unwrap_or(&p.text)
                .replace(['\u{fffc}', '\u{ad}', '\u{200b}'], "")
                .split_whitespace()
                .collect::<Vec<_>>()
                .join(" ");
            if title.is_empty() {
                continue;
            }
            tree.push(
                b.level,
                OutlineNode::new(title, XyzDestination::new(first, point)).with_open(b.open),
            );
        }
    }
    if tree.stack.is_empty() {
        return None;
    }
    tree.close(i8::MIN);
    Some(tree.roots)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn missing_levels_attach_to_the_nearest_ancestor() {
        let mut tree = Tree::default();
        for (level, depth) in [
            (1, 1),
            (4, 2),
            (5, 3),
            (3, 2),
            (4, 3),
            (4, 3),
            (0, 1),
            (-1, 1),
        ] {
            let dest = XyzDestination::new(0, Point::from_xy(10., 20.));
            tree.push(level, OutlineNode::new("Title".into(), dest));
            assert_eq!(tree.stack.len(), depth);
        }
    }

    #[test]
    fn a_destination_and_a_visible_title_are_required() {
        let mut p = Paragraph::default();
        p.text("Chapter");
        let dest = Some((0, Point::from_xy(10., 20.)));
        let build_one = |p: &Paragraph, d| build(std::slice::from_ref(p), &[d], |i| i..i + 1);
        assert!(build_one(&p, dest).is_none());
        p.bookmark(0, None, true);
        assert!(build_one(&p, None).is_none());
        assert!(build_one(&p, dest).is_some());
        p.bookmark(1, Some(" \u{fffc}".into()), false);
        assert!(build_one(&p, dest).is_none());
    }
}
