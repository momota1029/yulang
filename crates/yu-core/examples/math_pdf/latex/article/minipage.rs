//! Preserve the box and its editable contents. Never copy arbitrary
//! scene tokens into an optional dimension or environment name.
use super::super::close_lists;
use std::fmt::Write;
use yu_core::typeset::pdf::mixed::japanese::imported::PaneSpec;

#[derive(Default)]
pub(in super::super) struct Minipages(Vec<(PaneSpec, bool)>);

fn begin(out: &mut String, spec: PaneSpec, width: u16) {
    out.push_str(r"\begin{minipage}");
    if spec.align != 'c' || spec.fixed {
        write!(out, "[{}]", spec.align).unwrap();
    }
    if spec.fixed {
        write!(out, r"[\textheight][{}]", spec.align).unwrap();
    }
    let scale = if width == 10_000 {
        String::new()
    } else {
        (f64::from(width) / 10_000.).to_string()
    };
    writeln!(out, r"{{{scale}\linewidth}}%").unwrap();
}

impl Minipages {
    pub(in super::super) fn active(&self) -> bool {
        !self.0.is_empty()
    }

    pub(in super::super) fn marker(
        &mut self,
        name: &str,
        lists: &mut Vec<&str>,
        out: &mut String,
    ) -> Result<bool, String> {
        let (tag, value) = name.split_once(' ').unwrap_or((name, ""));
        match tag {
            "pane" | "pair" => {
                if self.0.len() >= 16 {
                    return Err("too many nested minipages".into());
                }
                let spec = PaneSpec::read(value, tag == "pane")?;
                close_lists(lists, 0, out);
                if spec.centered {
                    out.push_str("\n\n\\begin{center}\n");
                    if spec.rule {
                        out.push_str(r"\fbox{");
                    }
                } else {
                    out.push_str("\n\n\\noindent");
                }
                begin(out, spec, spec.left);
                self.0.push((spec, false));
            }
            "other" => {
                let (spec, switched) = self.0.last_mut().ok_or("unexpected second minipage")?;
                if *switched || spec.right == 0 {
                    return Err("unexpected second minipage".into());
                }
                *switched = true;
                close_lists(lists, 0, out);
                out.push_str("\n\\end{minipage}\\hfill");
                if spec.rule {
                    out.push_str(r"\vrule\hfill");
                }
                out.push_str("%\n");
                begin(out, *spec, spec.right);
            }
            "endpane" | "endpair" => {
                let (spec, switched) = self.0.pop().ok_or("unexpected end of minipage")?;
                if (spec.right > 0) != switched || (tag == "endpair") != switched {
                    return Err("mismatched end of minipage".into());
                }
                close_lists(lists, 0, out);
                out.push_str("\n\\end{minipage}");
                if spec.centered {
                    if spec.rule {
                        out.push('}');
                    }
                    out.push_str("\n\\end{center}\n");
                } else {
                    out.push_str("\\par\n");
                }
            }
            _ => return Ok(false),
        }
        Ok(true)
    }

    pub(in super::super) fn finish(self) -> Result<(), String> {
        if !self.0.is_empty() {
            return Err("unclosed minipage".into());
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::{super::super::export, Minipages};

    #[test]
    fn named_boxes_keep_their_own_width_and_literal_contents() {
        let source = concat!(
            "statement-end 1 layout\npair t 4500 5000 1 0\n|\n",
            "statement-end 1 layout\npane c\n|\n",
            "code-block 1 listing\nlisting C\n|void test() {\n|\treturn;\n|}\n",
            "statement-end 1 layout\nendpane\n|\n",
            "statement-end 1 layout\nother\n|\n",
            "paragraph 1 \n\n|\ntext 1 \n\n|Other\n",
            "statement-end 1 layout\nendpair\n|\n",
        );
        let tex = export(source).unwrap();
        assert_eq!(tex.matches(r"\begin{minipage}").count(), 3);
        assert_eq!(tex.matches(r"\end{minipage}").count(), 3);
        assert!(tex.contains(r"\begin{minipage}[t]{0.45\linewidth}"));
        assert!(tex.contains(r"\begin{minipage}{\linewidth}"));
        assert!(tex.contains(r"\hfill\vrule\hfill%"));
        assert!(tex.contains("void test() {\n\treturn;\n}\n"));
        assert!(export(&source.replace("endpane", "endpair")).is_err());
    }

    #[test]
    fn centered_frame_uses_the_inner_width_and_balances_the_wrapper() {
        let mut panes = Minipages::default();
        let mut out = String::new();
        for token in ["pane c 9100 1", "endpane", "pane t 8000 0", "endpane"] {
            assert!(panes.marker(token, &mut vec![], &mut out).unwrap());
        }
        panes.finish().unwrap();
        assert!(out.contains(r"\fbox{\begin{minipage}{0.91\linewidth}%"));
        assert!(out.contains(r"\begin{minipage}[t]{0.8\linewidth}%"));
        assert_eq!(out.matches(r"\end{minipage}}").count(), 1);
        assert_eq!(out.matches(r"\end{center}").count(), 2);
    }

    #[test]
    fn invalid_boxes_cannot_escape_into_the_document() {
        for spec in [
            "pane t]{}",
            "pane c 0 1",
            "pane c 10001 0",
            "pane t 9100 2",
            "pane c 9100 1 extra",
            "pair t 9000 3000 0 1",
            "other",
            "endpair",
        ] {
            assert!(
                Minipages::default()
                    .marker(spec, &mut Vec::new(), &mut String::new())
                    .is_err()
            );
        }
    }
}
