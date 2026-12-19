//! Join the actual panel occurrences with compiler-confirmed calls. Do
//! not guess the command from overlapping ink or from the argument text.
use super::{Origins, PanelSource};
use std::collections::HashMap;
use yu_core::effect::nominal::syntax::script::Script;

impl Origins {
    pub(in super::super) fn panel_sources(
        &self,
        source: &str,
        script: &Script,
    ) -> Vec<Option<PanelSource>> {
        if self.panels.is_empty() {
            return Vec::new();
        }
        let mut calls: HashMap<_, _> = script.panel_calls().collect();
        let mut seen = std::collections::HashSet::new();
        for (span, _, _) in self.panels.iter().flatten() {
            if !seen.insert(span) {
                calls.remove(span);
            }
        }
        self.panels
            .iter()
            .map(|panel| {
                let (command, x, y) = panel.as_ref()?;
                let raw = source.get(command.clone())?;
                let call = calls.get(command)?;
                let mut target = PanelSource {
                    command: command.clone(),
                    x: None,
                    y: None,
                };
                if let Some([a, b]) = call {
                    let valid = |range: &std::ops::Range<usize>, value: u32| {
                        let token = raw.get(range.clone())?;
                        if !token.bytes().all(|b| b.is_ascii_digit())
                            || token.parse::<u32>().ok()? != value
                        {
                            return None;
                        }
                        Some(command.start + range.start..command.start + range.end)
                    };
                    if let (Some(a), Some(b)) = (valid(a, *x), valid(b, *y)) {
                        target.x = Some(a);
                        target.y = Some(b);
                    }
                }
                Some(target)
            })
            .collect()
    }
}
