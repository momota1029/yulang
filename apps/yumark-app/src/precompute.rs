//! Enumerate a small button-only app at publication time. Emit the
//! complete graph or an error, never a page with missing interactions.
use super::{App, Frame, Node, screen};
use serde::Serialize;
use std::collections::{BTreeMap, VecDeque};

#[derive(Serialize)]
pub struct Page {
    pub screen: Vec<Node>,
    /// A button id maps to a zero-based page number.
    pub next: BTreeMap<String, usize>,
}

impl App {
    pub fn precompute(mut self) -> Result<Vec<Page>, String> {
        const MAX_PAGES: usize = 64;
        const MAX_CLICKS: usize = 512;
        let mut visited = Vec::<Frame>::new();
        let mut pending = VecDeque::new();
        let mut transitions = Vec::new();
        let mut clicks = 0;
        loop {
            let mut buttons = BTreeMap::new();
            for node in screen::walk(self.screen()) {
                let id = match node {
                    Node::Button { id, .. } => id,
                    Node::Editor {
                        id,
                        action: Some(_),
                        ..
                    } => {
                        return Err(format!(
                            "editor {id:?} accepts free input; use the Wasm build"
                        ));
                    }
                    _ => continue,
                };
                clicks += 1;
                if clicks > MAX_CLICKS {
                    return Err("more than 512 button transitions; use the Wasm build".into());
                }
                // Use the same registration, argument checks and parent
                // handlers as a live click, without committing the result.
                let candidate = self
                    .prepare_click(self.revision, id)
                    .map_err(|e| format!("page {}, button {id:?}: {e}", visited.len()))?
                    .frame;
                // The full state AND screen determine the next event. Two
                // identical displays may have different hidden counters.
                let index = visited
                    .iter()
                    .chain([&self.frame])
                    .chain(&pending)
                    .position(|frame| frame == &candidate);
                let target = match index {
                    Some(i) => i,
                    None => {
                        let i = visited.len() + 1 + pending.len();
                        if i >= MAX_PAGES {
                            return Err("more than 64 pages; use the Wasm build".into());
                        }
                        pending.push_back(candidate);
                        i
                    }
                };
                buttons.insert(id.clone(), target);
            }
            transitions.push(buttons);
            visited.push(self.frame);
            let Some(frame) = pending.pop_front() else {
                break;
            };
            self.frame = frame;
        }
        Ok(visited
            .into_iter()
            .zip(transitions)
            .map(|(frame, next)| Page {
                screen: frame.screen,
                next,
            })
            .collect())
    }
}
