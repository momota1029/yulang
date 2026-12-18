//! Qualified completion is an explicit query, independent of the checked
//! revision. In particular a trailing `::` may have no valid syntax tree.
use super::*;

impl Prelude {
    /// `start` is the UTF-8 offset immediately after the final `::`.
    /// Supply the same source policy as for analysis. Only link the
    /// temporary revision, never infer or run it.
    pub fn editor_members(
        &self,
        path: &Path,
        text: &str,
        sources: Option<&HashMap<PathBuf, Arc<str>>>,
        start: usize,
    ) -> Vec<String> {
        let Some(before) = text.get(..start).filter(|s| s.ends_with("::")) else {
            return Vec::new();
        };
        // An ordinary identifier also makes empty tails and partial
        // keywords parseable. Nothing from this tree escapes as a span.
        let scratch = format!("{before}candidate{}", &text[start..]);
        let Ok(surface) = self.surface(scratch.into()) else {
            return Vec::new();
        };
        let Ok(Some(link)) = self.link_script(&surface, Some(path), false, sources, None) else {
            return Vec::new();
        };
        for (i, item) in Link::stream(Some(&link), &surface.root).enumerate() {
            if !span(item.text_range()).contains(&start)
                || !matches!(link.source_of(&item), Some(None))
            {
                continue;
            }
            let Some(leaf) = item
                .token_at_offset(rowan::TextSize::try_from(start).unwrap())
                .right_biased()
                .filter(|t| {
                    t.kind() == K::Identifier && usize::from(t.text_range().start()) == start
                })
                .and_then(|t| t.parent())
                .filter(|n| n.kind() == K::PathTail)
            else {
                continue;
            };
            let mut rest = Vec::new();
            let mut previous = leaf.prev_sibling();
            while let Some(node) = previous {
                match node.kind() {
                    K::IdentifierExpression => {
                        rest.reverse();
                        return link.at(i).members(&node, &rest);
                    }
                    K::PathTail => {
                        previous = node.prev_sibling();
                        rest.push(node);
                    }
                    _ => break,
                }
            }
        }
        Vec::new()
    }
}
