//! Keep the caption and the body of a floating figure or table together.
//! Older Japanese manuscripts use anonymous, fixed paragraph groups.
use std::fmt::Write;

pub(super) enum Group {
    Same,
    Emergency,
    Spaced,
    Quote(&'static str),
    Float(&'static str, bool),
}

pub(super) fn active(stack: &[Group]) -> Option<&'static str> {
    stack.iter().rev().find_map(|group| match group {
        Group::Float(env, _) => Some(env.trim_end_matches('*')),
        _ => None,
    })
}

pub(super) fn centered_float(stack: &[Group]) -> bool {
    matches!(stack.last(), Some(Group::Float(_, true)))
}

// A caption or the end of a float already ends horizontal mode. Other
// content needs a paragraph break, notably two consecutive sketches.
pub(super) fn end_object(out: &mut String, rest: &[super::Span]) {
    out.push('\n');
    if let Some(next) = rest.first()
        && !(next.family == "layout"
            && matches!(
                next.name,
                "endgroup"
                    | "caption"
                    | "colon-caption"
                    | "caption-star-figure"
                    | "caption-star-table"
            ))
    {
        out.push('\n');
    }
}

fn valid(placement: &str) -> bool {
    placement.is_empty()
        || placement == "H"
        || (placement.bytes().all(|c| b"htbp!".contains(&c))
            && placement.bytes().any(|c| c != b'!'))
}

const SKIP: &str = "\n\\par\\addvspace{\\intextsep}\n";

impl Group {
    pub(super) fn open(
        stack: &[Self],
        mode: &str,
        out: &mut String,
        index: &mut super::Index,
    ) -> Result<Self, String> {
        if stack.len() >= 48 {
            return Err("too many nested paragraph groups".into());
        }
        if let Some(value) = mode.strip_prefix("emergency ") {
            let em = value
                .parse::<f64>()
                .ok()
                .filter(|v| (0.0..=14400.0).contains(v))
                .ok_or("invalid emergency stretch")?;
            if !out.is_empty() && !out.ends_with('\n') {
                out.push_str("\n\n");
            }
            writeln!(out, "{{\\emergencystretch={em}em").unwrap();
            return Ok(Self::Emergency);
        }
        match mode {
            "same" => {
                // TeX applies \interlinepenalty when a paragraph ends.
                // Finish the preceding one before changing that penalty.
                super::start_line(out);
                out.push_str("\n\\begin{samepage}\n");
                return Ok(Self::Same);
            }
            "quote" | "quotation" => {
                let env = if mode == "quote" {
                    "quote"
                } else {
                    "quotation"
                };
                write!(out, "\n\\begin{{{env}}}").unwrap();
                return Ok(Self::Quote(env));
            }
            "float" | "centered" => {
                out.push_str(SKIP);
                return Ok(Self::Spaced);
            }
            _ => {}
        }
        let mut args = mode.splitn(3, ' ');
        let env = match args.next() {
            Some("figure") => "figure",
            Some("figure*") => "figure*",
            Some("table") => "table",
            Some("table*") => "table*",
            _ => return Err("invalid paragraph group".into()),
        };
        let centered = match args.next() {
            Some("centered") => true,
            Some("plain") => false,
            _ => return Err("invalid float alignment".into()),
        };
        let placement = args.next().unwrap_or_default();
        if !valid(placement) {
            return Err("invalid float placement".into());
        }
        if active(stack).is_some() {
            return Err("nested floating environments".into());
        }
        index.here_float |= placement == "H";
        write!(out, "\n\\begin{{{env}}}").unwrap();
        if !placement.is_empty() {
            write!(out, "[{placement}]").unwrap();
        }
        out.push('\n');
        if centered {
            out.push_str("\\centering\n");
        }
        Ok(Self::Float(env, centered))
    }

    pub(super) fn close(self, out: &mut String) {
        match self {
            Self::Emergency => out.push_str("\\par}\n"),
            Self::Same => {
                // The last paragraph must end while the penalty is
                // still active, even if the group contains only prose.
                if !out.ends_with('\n') {
                    out.push_str("\n\n");
                }
                out.push_str("\\end{samepage}\n");
            }
            Self::Spaced => out.push_str(SKIP),
            Self::Quote(env) => writeln!(out, "\n\\end{{{env}}}").unwrap(),
            Self::Float(env, _) => {
                if !out.ends_with('\n') {
                    out.push('\n');
                }
                writeln!(out, "\\end{{{env}}}").unwrap();
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::Index;
    use super::*;

    #[test]
    fn only_known_placements_can_reach_the_document() {
        for mode in [
            "table centered htbp",
            "figure* plain !t",
            "table plain H",
            "figure centered",
        ] {
            let mut body = String::new();
            let mut index = Index::default();
            let group = Group::open(&[], mode, &mut body, &mut index).unwrap();
            assert_eq!(index.here_float, mode.ends_with('H'));
            let expected = body.clone();
            assert!(Group::open(&[group], mode, &mut body, &mut index).is_err());
            assert_eq!(body, expected);
        }
        for mode in [
            "table* plain Hp",
            "figure centered !",
            "figure plain h t",
            r"table plain t]\input{x}",
            "figure bogus t",
            "unknown plain t",
        ] {
            let mut body = String::new();
            assert!(Group::open(&[], mode, &mut body, &mut Index::default()).is_err());
            assert!(body.is_empty());
        }
    }
}
