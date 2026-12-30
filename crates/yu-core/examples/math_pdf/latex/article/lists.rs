//! Preserve the starting value and indentation of imported enumitem
//! groups. A new list-start span need not be a new TeX list: the editor
//! represents the blank line before an item with another list-start.
use super::super::super::scene::list::Label;
use super::super::Span;
use super::{ArticlePage, imported};
use std::fmt::Write;

// An explicitly delimited list can contain paragraphs, displays and
// nested lists. Its end is independent of the Markdown paragraph parser.
pub(in super::super) struct Group<'a> {
    env: &'static str,
    style: &'a str,
    next: u32,
    count: u32,
}

impl<'a> Group<'a> {
    pub(in super::super) fn begin(
        out: &mut String,
        data: &'a str,
        inherit: bool,
    ) -> Result<Self, String> {
        let (
            style,
            start,
            imported::Sequence {
                margin,
                spacing,
                compact,
                around,
            },
        ) = imported::Sequence::read(data)?;
        let label = Label::read(style)?;
        let env = match label {
            Label::Bullet => "itemize",
            Label::Description => "description",
            _ => "enumerate",
        };
        let mut opts = Vec::new();
        if !matches!(style, "ams" | "decimal" | "bullet" | "description") {
            let value = match label {
                Label::Parentheses => r"(\arabic*)",
                Label::Right => r"\arabic*)",
                Label::Decimal => r"\arabic*.",
                Label::Roman(false) => r"(\roman*)",
                Label::Roman(true) => r"(\Roman*)",
                Label::Alpha {
                    upper: false,
                    dot: false,
                } => r"(\alph*)",
                Label::Alpha {
                    upper: true,
                    dot: false,
                } => r"(\Alph*)",
                Label::Alpha {
                    upper: false,
                    dot: true,
                } => r"\alph*.",
                Label::Alpha {
                    upper: true,
                    dot: true,
                } => r"\Alph*.",
                Label::Bullet | Label::Description | Label::Custom => {
                    return Err("invalid numbering style".into());
                }
            };
            opts.push(if inherit {
                format!("label={value}")
            } else {
                format!(r"label=\textup{{{value}}}")
            });
        }
        if start != 1 && env == "enumerate" {
            opts.push(format!("start={start}"));
        }
        if let Some(margin) = margin {
            opts.push(format!("leftmargin={margin}"));
        }
        if compact {
            opts.push("nosep".into());
        }
        if let Some(around) = around {
            opts.push(format!("topsep={around}"));
        }
        if let Some(spacing) = spacing {
            opts.push(format!("itemsep={spacing}"));
        }
        super::super::start_line(out);
        write!(out, "\\begin{{{env}}}").unwrap();
        if !opts.is_empty() {
            write!(out, "[{}]", opts.join(",")).unwrap();
        }
        out.push('\n');
        Ok(Self {
            env,
            style,
            next: start,
            count: 0,
        })
    }

    pub(in super::super) fn item(&mut self, span: &Span, explicit: bool) -> Result<(), String> {
        let n = if self.env != "enumerate" {
            "-".to_owned()
        } else {
            self.next.to_string()
        };
        if span.name != self.style || span.text != format!("0 {n}") {
            return Err("item outside its numbered sequence".into());
        }
        if !explicit {
            self.next += 1;
        }
        self.count += 1;
        Ok(())
    }

    pub(in super::super) fn finish(self, out: &mut String) -> Result<(), String> {
        if self.count == 0 {
            return Err("empty list".into());
        }
        super::super::start_line(out);
        writeln!(out, "\\end{{{}}}", self.env).unwrap();
        Ok(())
    }
}

pub(in super::super) fn options(
    part: &Span,
    depth: usize,
    page: &ArticlePage,
    in_proof: bool,
) -> Result<Option<String>, String> {
    if part.family != "layout" {
        return Ok(None);
    }
    let Some(data) = part.name.strip_prefix("list-next ") else {
        return Ok(None);
    };
    let spec = imported::ListSpec::read(data)?;
    if depth != 0 || page.unscaled(spec.left) >= page.width {
        return Err("invalid imported list width or depth".into());
    }
    if (spec.style == "bullet") != part.text.ends_with(" -") {
        return Err("imported list marker does not match its item".into());
    }
    // Only fixed patterns enter the label. In particular, the raw style
    // string from a manuscript can never supply a control sequence.
    let label = match spec.style {
        "alpha" => r"(\alph*)",
        "Alpha" => r"(\Alph*)",
        "alpha-dot" => r"\alph*.",
        "paren" => r"(\arabic*)",
        "right" => r"\arabic*)",
        "bullet" => r"\textbullet",
        "decimal" => r"\arabic*.",
        _ => return Err("unsupported label style".into()),
    };
    let mut opts = format!(
        "label={{{label}}},leftmargin={:.3}bp,itemsep={:.3}bp",
        page.unscaled(spec.left),
        page.unscaled(spec.sep)
    );
    if spec.style != "bullet" {
        write!(opts, ",start={}", spec.start).unwrap();
        // The importer keeps the first item beside the proof heading.
        // The rest of that same list starts without a second top skip.
        if in_proof && spec.start > 1 {
            opts.push_str(",topsep=0pt");
        }
    }
    Ok(Some(opts))
}

impl ArticlePage {
    pub(in super::super) fn lists(&self, out: &mut String, descriptions: bool) {
        let topsep = 0.5 * self.cv;
        let zw = f64::from(self.em) * self.cjk;
        out.push_str("\\usepackage{enumitem}\n");
        if self.jsclasses() {
            writeln!(out,r"\setlist[1]{{leftmargin={:.5}bp,labelsep={:.5}bp,topsep={topsep:.5}bp,partopsep=0pt,itemsep=0pt,parsep=0pt}}",3.*zw,0.5*zw).unwrap();
            if descriptions {
                writeln!(out, r"\setlist[description,1]{{labelsep={zw:.5}bp}}").unwrap();
            }
        } else if descriptions
            && self.xe.is_none()
            && let Some(native) = &self.native
        {
            // LuaTeX-ja exposes a dimension, while upTeX has a primitive unit.
            writeln!(
                out,
                r"\setlist[description,1]{{labelsep=1{}}}",
                native.zw_unit
            )
            .unwrap();
        }
    }
}
