//! Preserve the starting value and indentation of imported enumitem
//! groups. A new list-start span need not be a new TeX list: the editor
//! represents the blank line before an item with another list-start.
use super::super::Span;
use super::{ArticlePage, imported};
use std::fmt::Write;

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
    if depth != 0 || spec.left >= page.width {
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
        spec.left, spec.sep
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
    pub(in super::super) fn lists(&self, out: &mut String) {
        let topsep = 0.5 * self.cv;
        let zw = f64::from(self.em) * self.cjk;
        out.push_str("\\usepackage{enumitem}\n");
        if self.xe.is_none() {
            writeln!(out,r"\setlist[1]{{leftmargin={:.5}bp,labelsep={:.5}bp,topsep={topsep:.5}bp,partopsep=0pt,itemsep=0pt,parsep=0pt}}",3.*zw,0.5*zw).unwrap();
        }
    }
}
