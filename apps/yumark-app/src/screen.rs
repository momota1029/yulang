//! Screen packets emitted by the Yulang renderer and ordered edits for a host view.

use serde::Serialize;
use std::collections::{HashMap, HashSet};

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Node {
    Workspace {
        children: Vec<Node>,
    },
    Inbox {
        id: String,
        title: String,
        children: Vec<Node>,
    },
    Column {
        id: String,
        children: Vec<Node>,
    },
    Row {
        id: String,
        children: Vec<Node>,
    },
    Text {
        text: String,
    },
    Button {
        id: String,
        action: String,
        args: Vec<String>,
        title: String,
    },
    Editor {
        id: String,
        value: String,
        #[serde(skip_serializing_if = "Option::is_none")]
        action: Option<String>,
    },
}

impl Node {
    pub fn id(&self) -> Option<&str> {
        match self {
            Self::Inbox { id, .. }
            | Self::Column { id, .. }
            | Self::Row { id, .. }
            | Self::Button { id, .. }
            | Self::Editor { id, .. } => Some(id),
            Self::Workspace { .. } | Self::Text { .. } => None,
        }
    }
}

/// Visit each visible node before its children, in document order.
pub fn walk(nodes: &[Node]) -> impl Iterator<Item = &Node> {
    let mut stack: Vec<_> = nodes.iter().rev().collect();
    std::iter::from_fn(move || {
        let node = stack.pop()?;
        if let Node::Workspace { children }
        | Node::Inbox { children, .. }
        | Node::Column { children, .. }
        | Node::Row { children, .. } = node
        {
            stack.extend(children.iter().rev());
        }
        Some(node)
    })
}

pub(crate) const MAX_BYTES: usize = 1 << 20;
const MAX_NODES: usize = 4096;
const MAX_DEPTH: usize = 32;
pub(crate) const MAX_ITEMS: usize = 4096;

/// The state and screen commit together. A malformed suffix invalidates both.
pub(crate) fn decode(bytes: &[u8]) -> Result<(Vec<String>, Vec<Node>), String> {
    if bytes.len() > MAX_BYTES {
        return Err("screen packet exceeds byte limit".into());
    }
    let mut packet = Packet {
        rest: bytes
            .strip_prefix(b"YU1\n")
            .ok_or("expected YU1 screen header")?,
        ids: HashSet::new(),
        nodes: 0,
    };
    let state = packet.list()?;
    let roots = packet.children(0)?;
    // Legacy apps may still return an ordinary forest. Explicit layout
    // roots describe the entire screen, including exactly one workspace.
    let layouts = roots
        .iter()
        .filter(|n| matches!(n, Node::Workspace { .. } | Node::Inbox { .. }))
        .count();
    if layouts != 0 {
        if layouts != roots.len() {
            return Err("wrap ordinary root nodes in workspace or inbox".into());
        }
        if roots
            .iter()
            .filter(|n| matches!(n, Node::Workspace { .. }))
            .count()
            != 1
        {
            return Err("expected exactly one workspace".into());
        }
    }
    Ok((state, roots))
}

struct Packet<'a> {
    rest: &'a [u8],
    ids: HashSet<&'a str>,
    nodes: usize,
}

impl<'a> Packet<'a> {
    fn count(&mut self, limit: usize) -> Result<usize, String> {
        let mut value = 0;
        for (i, &byte) in self.rest.iter().enumerate() {
            match byte {
                b':' if i != 0 => {
                    self.rest = &self.rest[i + 1..];
                    return Ok(value);
                }
                b'0'..=b'9' => {
                    value = value * 10 + usize::from(byte - b'0');
                    if value > limit {
                        return Err("screen length or item count exceeds limit".into());
                    }
                }
                _ => return Err("expected decimal screen length followed by ':'".into()),
            }
        }
        Err("truncated screen length".into())
    }

    fn field(&mut self) -> Result<&'a str, String> {
        let count = self.count(MAX_BYTES)?;
        let (field, tail) = self
            .rest
            .split_at_checked(count)
            .ok_or("truncated screen field")?;
        self.rest = tail;
        std::str::from_utf8(field).map_err(|_| "screen field is not valid UTF-8".into())
    }

    fn list(&mut self) -> Result<Vec<String>, String> {
        let count = self.count(MAX_ITEMS)?;
        (0..count).map(|_| Ok(self.field()?.to_owned())).collect()
    }

    fn id(&mut self) -> Result<String, String> {
        let id = self.field()?;
        if id.is_empty() {
            return Err("empty screen id".into());
        }
        if !self.ids.insert(id) {
            return Err(format!("duplicate screen id {id:?}"));
        }
        Ok(id.to_owned())
    }

    fn children(&mut self, depth: usize) -> Result<Vec<Node>, String> {
        if depth > MAX_DEPTH {
            return Err("screen nesting exceeds limit".into());
        }
        let mut nodes = Vec::new();
        while let Some((&tag, tail)) = self.rest.split_first() {
            self.rest = tail;
            if tag == b';' {
                if depth == 0 {
                    return Err("unexpected screen container terminator".into());
                }
                return Ok(nodes);
            }
            self.nodes += 1;
            if self.nodes > MAX_NODES {
                return Err("screen node count exceeds limit".into());
            }
            nodes.push(match tag {
                b'W' | b'P' if depth != 0 => {
                    return Err("workspace and inbox must be top-level nodes".into());
                }
                b'W' => Node::Workspace {
                    children: self.children(depth + 1)?,
                },
                b'P' => Node::Inbox {
                    id: self.id()?,
                    title: self.field()?.to_owned(),
                    children: self.children(depth + 1)?,
                },
                b'C' => Node::Column {
                    id: self.id()?,
                    children: self.children(depth + 1)?,
                },
                b'R' => Node::Row {
                    id: self.id()?,
                    children: self.children(depth + 1)?,
                },
                b'T' => Node::Text {
                    text: self.field()?.to_owned(),
                },
                b'B' => Node::Button {
                    id: self.id()?,
                    action: self.field()?.to_owned(),
                    args: self.list()?,
                    title: self.field()?.to_owned(),
                },
                b'E' | b'I' => Node::Editor {
                    id: self.id()?,
                    value: self.field()?.to_owned(),
                    action: (tag == b'I')
                        .then(|| self.field().map(str::to_owned))
                        .transpose()?,
                },
                _ => return Err(format!("unknown screen tag 0x{tag:02x}")),
            });
        }
        if depth != 0 {
            return Err("unterminated screen container".into());
        }
        Ok(nodes)
    }
}

/// Apply in order. Every path is a zero-based array of child indices in the
/// current tree. A move removes a sibling at `from` before inserting at `path`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "op", rename_all = "snake_case")]
pub enum Patch {
    Insert { path: Vec<usize>, node: Node },
    Remove { path: Vec<usize> },
    Replace { path: Vec<usize>, node: Node },
    Move { from: Vec<usize>, path: Vec<usize> },
}

/// Match controls by stable id within a parent. Inserting a label or removing
/// a button must not recreate an adjacent editor and lose its selection.
pub fn diff(before: &[Node], after: &[Node]) -> Vec<Patch> {
    let mut edits = Vec::new();
    siblings(before, after, &mut Vec::new(), &mut edits);
    edits
}

fn siblings(before: &[Node], after: &[Node], path: &mut Vec<usize>, edits: &mut Vec<Patch>) {
    let start = before.iter().zip(after).take_while(|(a, b)| a == b).count();
    let mut before = &before[start..];
    let mut after = &after[start..];
    while !before.is_empty() && before.last() == after.last() {
        before = &before[..before.len() - 1];
        after = &after[..after.len() - 1];
    }
    if before.is_empty() && after.is_empty() {
        return;
    }

    // Unkeyed siblings are either text in reading order or the single
    // workspace. Neither needs a synthetic ID in the author's namespace.
    let mut by_id: HashMap<_, _> = before
        .iter()
        .enumerate()
        .filter_map(|(i, node)| Some((node.id()?, i)))
        .collect();
    let mut unkeyed = before
        .iter()
        .enumerate()
        .filter_map(|(i, node)| node.id().is_none().then_some(i));
    let mut keep = vec![false; before.len()];
    let matches: Vec<_> = after
        .iter()
        .map(|node| {
            let old = match node.id() {
                Some(id) => by_id.remove(id),
                None => unkeyed.next(),
            };
            if let Some(i) = old {
                keep[i] = true;
            }
            old
        })
        .collect();

    let mut live = Vec::new();
    for (i, retained) in keep.into_iter().enumerate() {
        if retained {
            live.push(i);
        } else {
            path.push(start + live.len());
            edits.push(Patch::Remove { path: path.clone() });
            path.pop();
        }
    }

    for (i, (new, old)) in after.iter().zip(matches).enumerate() {
        path.push(start + i);
        if let Some(j) = old {
            if live[i] != j {
                let at = i + live[i..].iter().position(|&k| k == j).unwrap();
                live[i..=at].rotate_right(1);
                let mut from = path.clone();
                *from.last_mut().unwrap() = start + at;
                edits.push(Patch::Move {
                    from,
                    path: path.clone(),
                });
            }
            match (&before[j], new) {
                (
                    Node::Inbox {
                        title: x,
                        children: a,
                        ..
                    },
                    Node::Inbox {
                        title: y,
                        children: b,
                        ..
                    },
                ) if x == y => siblings(a, b, path, edits),
                (Node::Workspace { children: a }, Node::Workspace { children: b })
                | (Node::Column { children: a, .. }, Node::Column { children: b, .. })
                | (Node::Row { children: a, .. }, Node::Row { children: b, .. }) => {
                    siblings(a, b, path, edits)
                }
                (a, b) if a == b => {}
                _ => edits.push(Patch::Replace {
                    path: path.clone(),
                    node: new.clone(),
                }),
            }
        } else {
            live.insert(i, before.len());
            edits.push(Patch::Insert {
                path: path.clone(),
                node: new.clone(),
            });
        }
        path.pop();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn tree(body: &str) -> Vec<Node> {
        decode(format!("YU1\n0:{body}").as_bytes()).unwrap().1
    }

    #[test]
    fn byte_lengths_preserve_embedded_tags_and_non_ascii_text() {
        let raw = concat!(
            "YU1\n2:0:3:猫",
            "C1:cT3:文R1:r",
            "E1:e8:💡;\nB:",
            "B1:b4:echo2:0:5:R1:x;6:送信;;",
        );
        let (state, nodes) = decode(raw.as_bytes()).unwrap();
        assert_eq!(state, ["", "猫"]);
        let order: Vec<_> = walk(&nodes).collect();
        assert_eq!(
            order.iter().map(|n| n.id()).collect::<Vec<_>>(),
            [Some("c"), None, Some("r"), Some("e"), Some("b")]
        );
        assert!(matches!(order[1], Node::Text { text } if text == "文"));
        assert!(matches!(order[3], Node::Editor {value,..} if value == "💡;\nB:"));
        assert!(matches!(order[4], Node::Button {action,args,title,..}
                  if action == "echo" && args == &["", "R1:x;"] && title == "送信"));
    }

    #[test]
    fn malformed_packet_is_rejected_as_a_whole() {
        for bytes in [
            b"YU2\n0:".as_slice(),
            b"YU1\n",
            b"YU1\n1:",
            b"YU1\n0:T:",
            b"YU1\n0:T2:x",
            b"YU1\n0:T1:\xff",
            "YU1\n0:T1:猫".as_bytes(),
            b"YU1\n0:T0:X",
            b"YU1\n0:C1:c",
            b"YU1\n0:W",
            b"YU1\n0:W;P1:p1:x",
            b"YU1\n0:W;P0:1:x;",
            b"YU1\n0:W;P1:x1:a;P1:x1:b;",
            b"YU1\n0:;",
            b"YU1\n0:R0:;",
            b"YU1\n0:C1:cE1:x0:;R1:rB1:x1:f0:1:B;",
            b"YU1\n0:B1:b1:a1:0:",
            b"YU1\n0:T999999999999999999999999999999:",
        ] {
            assert!(decode(bytes).is_err(), "{bytes:?}");
        }
    }

    #[test]
    fn packet_limits_are_inclusive_and_apply_across_containers() {
        let nested = |n| {
            let mut packet = "YU1\n0:".to_owned();
            for i in 0..n {
                packet.push_str(&format!("R{}:{i}", i.to_string().len()));
            }
            packet + &";".repeat(n)
        };
        assert!(decode(nested(MAX_DEPTH).as_bytes()).is_ok());
        assert!(decode(nested(MAX_DEPTH + 1).as_bytes()).is_err());
        let many = format!("YU1\n0:C1:c{};", "T0:".repeat(MAX_NODES - 1));
        assert!(decode(many.as_bytes()).is_ok());
        assert!(decode((many + "T0:").as_bytes()).is_err());
        let list = format!("YU1\n{MAX_ITEMS}:{}", "0:".repeat(MAX_ITEMS));
        assert!(decode(list.as_bytes()).is_ok());
        assert!(
            decode(format!("YU1\n{}:{}", MAX_ITEMS + 1, "0:".repeat(MAX_ITEMS + 1)).as_bytes())
                .is_err()
        );
        assert!(
            decode(&vec![b'x'; MAX_BYTES + 1])
                .unwrap_err()
                .contains("byte limit")
        );
    }

    fn location<'a>(mut nodes: &'a mut Vec<Node>, path: &[usize]) -> (&'a mut Vec<Node>, usize) {
        let (&last, parents) = path.split_last().unwrap();
        for &i in parents {
            nodes = match &mut nodes[i] {
                Node::Workspace { children }
                | Node::Inbox { children, .. }
                | Node::Column { children, .. }
                | Node::Row { children, .. } => children,
                other => panic!("patch descends into {other:?}"),
            };
        }
        (nodes, last)
    }

    fn replay(before: &[Node], after: &[Node]) -> Vec<Patch> {
        let mut nodes = before.to_vec();
        let patches = diff(before, after);
        for patch in &patches {
            match patch {
                Patch::Insert { path, node } => {
                    let (children, i) = location(&mut nodes, path);
                    children.insert(i, node.clone());
                }
                Patch::Remove { path } => {
                    let (children, i) = location(&mut nodes, path);
                    children.remove(i);
                }
                Patch::Replace { path, node } => {
                    let (children, i) = location(&mut nodes, path);
                    children[i] = node.clone();
                }
                Patch::Move { from, path } => {
                    let (children, i) = location(&mut nodes, from);
                    let node = children.remove(i);
                    let (children, i) = location(&mut nodes, path);
                    children.insert(i, node);
                }
            }
        }
        assert_eq!(nodes, after, "{patches:?}");
        patches
    }

    #[test]
    fn changed_labels_and_insertions_leave_the_editor_in_place() {
        let old = tree("C1:cR1:rT1:aE1:e1:vT1:b;;");
        let new = tree("C1:cR1:rT1:xB1:b1:f0:1:FE1:e1:vT1:y;;");
        assert!(diff(&old, &old).is_empty());
        let patches = replay(&old, &new);
        assert_eq!(
            patches,
            [
                Patch::Replace {
                    path: vec![0, 0, 0],
                    node: Node::Text { text: "x".into() }
                },
                Patch::Insert {
                    path: vec![0, 0, 1],
                    node: tree("B1:b1:f0:1:F").pop().unwrap()
                },
                Patch::Replace {
                    path: vec![0, 0, 3],
                    node: Node::Text { text: "y".into() }
                },
            ]
        );
    }

    #[test]
    fn same_tab_and_workspace_receive_only_their_changed_children() {
        let old = tree("WT1:a;P1:y1:tE1:e1:w;");
        let new = tree("WT1:b;P1:y1:tE1:e1:u;");
        let patches = replay(&old, &new);
        assert_eq!(patches.len(), 2);
        for (i, patch) in patches.iter().enumerate() {
            assert!(matches!(patch, Patch::Replace {path,..} if path == &[i,0]));
        }
    }

    #[test]
    fn ordered_patches_replay_after_moves_and_nested_changes() {
        let variants = [
            "",
            "T0:",
            "C1:x;",
            "R1:xT1:t;",
            "E1:e1:zR1:rT1:a;B1:b1:f0:1:F",
            "B1:b1:f0:1:FR1:rT1:b;E1:e1:z",
            "T1:aE1:e1:zT1:bR1:rC1:x;;T1:c",
            "B1:b1:f2:0:1:!1:FE1:e1:wT1:bE1:y1:v",
            "W;",
            "WT1:a;P1:y1:tE1:e1:w;P1:z1:s;",
            "P1:z1:q;WT1:b;P1:y1:tE1:e1:u;",
        ]
        .map(tree);
        for a in &variants {
            for b in &variants {
                replay(a, b);
            }
        }
        assert!(
            replay(&variants[4], &variants[5])
                .iter()
                .any(|p| matches!(p, Patch::Move { .. }))
        );
    }
}
