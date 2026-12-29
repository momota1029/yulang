//! Join the actual panel occurrences with compiler-confirmed calls. Do
//! not guess the command from overlapping ink or from the argument text.
use super::{Origins, PanelSource};
use std::collections::HashMap;
use yu_core::effect::nominal::syntax::script::Script;

impl Origins {
    pub(in super::super) fn slide_boundary(&mut self, mark: &str) {
        if !self.collect || !matches!(mark, "slide-start" | "slide-pause") {
            return;
        }
        let site = self
            .stack
            .last()
            .filter(|s| !s.literal && s.file.is_none())
            .map(|s| s.span.clone());
        if mark == "slide-start" {
            self.slides.push(vec![site]);
        } else if let Some(slide) = self.slides.last_mut() {
            slide.push(site);
        }
    }

    // Insert at the end of the current step so later steps inherit the image.
    // Repeated and computed slides have no unambiguous insertion point.
    #[allow(dead_code)]
    pub(in super::super) fn slide_insertions(
        &self,
        source: &str,
        script: &Script,
    ) -> Vec<Vec<usize>> {
        if self.slides.is_empty() {
            return Vec::new();
        }
        let mut calls: HashMap<_, _> = script.slide_calls().collect();
        let indented: std::collections::HashSet<_> = script.indented_slides().collect();
        let mut seen = std::collections::HashSet::new();
        for span in self.slides.iter().flatten().flatten() {
            if !seen.insert(span) {
                calls.remove(span);
            }
        }
        let resolve = |sites: &[Option<std::ops::Range<usize>>]| {
            let slide = sites.first()?.as_ref()?;
            let raw = source.get(slide.clone())?;
            let standard = raw.starts_with("\\slide[")
                || raw.starts_with("\\frame[")
                || raw.starts_with("\\frame(");
            if *calls.get(slide)? || !standard {
                return None;
            }
            let close = if indented.contains(slide) {
                slide.end
            } else if raw.ends_with('}') {
                slide.end - 1
            } else {
                return None;
            };
            let mut previous = slide.start;
            let mut points = Vec::with_capacity(sites.len());
            for pause in &sites[1..] {
                let pause = pause.as_ref()?;
                if !*calls.get(pause)?
                    || pause.start <= previous
                    || pause.end > close
                    || source.get(pause.clone())? != "\\pause()"
                {
                    return None;
                }
                points.push(pause.start);
                previous = pause.end;
            }
            points.push(close);
            Some(points)
        };
        self.slides
            .iter()
            .map(|slide| resolve(slide).unwrap_or_default())
            .collect()
    }

    #[allow(dead_code)] // Native editor only. math_pdf shares this parser.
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

#[cfg(test)]
mod tests {
    use super::*;
    use std::{path::Path, sync::Arc};
    use yu_core::effect::nominal::syntax::script::ManuscriptSession;
    use yu_core::typeset::pdf::mixed::Panel;

    const PANEL: Panel = Panel {
        id: 0,
        x: 420,
        y: 90,
        width: 200,
        height: 60,
        wrap: true,
    };

    fn opens(source: &str, script: &Script, call: &str, x: Option<&str>) {
        let start = source.find(call).unwrap();
        let end = start + call.len();
        let panel = Panel {
            x: x.map_or(PANEL.x, |s| s.parse().unwrap()),
            ..PANEL
        };
        let mut sites = Origins::new(true, vec![]);
        sites
            .enter(&format!("embed:{start}:{end}"), source)
            .unwrap();
        sites.panel(panel);
        let result = sites.panel_sources(source, script);
        let item = result[0].as_ref().unwrap();
        assert_eq!(item.command, start..end);
        assert_eq!(item.x.clone().map(|r| &source[r]), x);
        assert_eq!(item.y.clone().map(|r| &source[r]), x.map(|_| "90"));
        if x.is_some() {
            let mut mismatch = Origins::new(true, vec![]);
            mismatch
                .enter(&format!("embed:{start}:{end}"), source)
                .unwrap();
            mismatch.panel(Panel {
                x: panel.x + 1,
                ..panel
            });
            let stale = mismatch.panel_sources(source, script).remove(0).unwrap();
            assert!(stale.x.is_none() && stale.y.is_none());
            sites.panel(Panel { id: 1, ..panel });
            assert!(
                sites
                    .panel_sources(source, script)
                    .iter()
                    .all(Option::is_none)
            );
        }
    }

    #[test]
    fn resolves_literal_coordinates_only_on_unique_standard_calls() {
        std::thread::Builder::new()
            .stack_size(32 * 1024 * 1024)
            .spawn(check)
            .unwrap()
            .join()
            .unwrap();
    }

    fn check() {
        let mut compiler = ManuscriptSession::new(Path::new("main.yu"), "paper", "site");
        let literal = r"\place(width=200, y= 90, x=420, height=60){本文}";
        let computed = r"\place(x=419+1, y=90, width=200, height=60){別}";
        let alias = r"\move(x=420, y=90, width=200, height=60){別名}";
        let prelude = r#"use std::mark::format::*
use std::mark::slides::{*, place as move}
use std::mark::typeset::*
my extent(d: _ -> [typography] phrase) = 200
my title = '[題]
my framed = '{\place(x=420,y=90,width=200,height=60){引用}}
write_presentation manuscript::get()

...

"#;
        let child = format!("emit manuscript::get()\n\n...\n\n\\slide[題]{{{literal}}}\n");
        let files = HashMap::from([("part.yu".into(), Arc::from(child))]);
        // Editing the title and either side of a place changes its site
        // and the following sites. Changing a coordinate changes the code.
        let edited = literal.replace("本文", "枠の中も編集");
        let moved = edited.replace("x=420", "x=42");
        for (title, before, call, x, reuse) in [
            ("[題]", "先", literal, "420", false),
            ("[長い題]", "先", literal, "420", true),
            ("[長い題]", "序の差し替え", literal, "420", true),
            ("[長い題]", "序の差し替え", &edited, "420", true),
            ("[長い題]", "序の差し替え", &moved, "42", false),
            ("[題]", "先", &moved, "42", true),
            ("(title)", "先", literal, "420", false),
            ("(title)", "長い文に差し替えた", literal, "420", true),
        ] {
            let source = format!(
                "{prelude}\\slide{title}{{\n{before}\n\n{call}\n\n{computed}\n\n{alias}\n}}\n\n\\slide(title, framed)\n\n\\embed mod part\n"
            );
            let (script, reused) = compiler
                .compile_with_sources(Arc::from(source.as_str()), &files, |_| {})
                .unwrap();
            assert_eq!(reused, reuse);
            opens(&source, script, call, Some(x));
            opens(&source, script, computed, None);
            assert_eq!(script.render_sources().len(), 1);
            // Neither the alias, the preamble quote nor the child
            // manuscript contributes a draggable command.
            for (span, _) in script.panel_calls() {
                let command = &source[span];
                assert!(command == call || command == computed);
            }
        }
        // A quotation in an earlier named argument can move coordinate
        // tokens inside a place. Recompile before reporting those offsets.
        for (word, reuse) in [("先", false), ("後", true), ("長くした", false)] {
            let call = format!(r"\place(width=extent('[{word}]), x=420, y=90, height=60){{本文}}");
            let source = format!("{prelude}\\slide[題]{{{call}}}\n");
            let (script, reused) = compiler
                .compile(Arc::from(source.as_str()), |_| {})
                .unwrap();
            assert_eq!(reused, reuse);
            opens(&source, script, &call, Some("420"));
        }
        // Local wrappers with the same name must not inherit that identity.
        let local = r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::slides::*

my place({x, y, width, height}, body: _ -> [typography] rows) =
    fragment body

write_presentation manuscript::get()

...

"#;
        let main = format!("{local}\\slide[題]{{{literal}}}\n");
        let (script, _) = compiler.compile(Arc::from(main), |_| {}).unwrap();
        assert_eq!(script.panel_calls().count(), 0);
    }
}
