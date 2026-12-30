//! Treat qualified names and paths in prose like \nolinkurl. The
//! punctuation belongs to the previous line. Neither the bytes nor the
//! ink change and a hyperlink can still be split into rectangles.
use super::super::super::Typewriter;
use super::{Boundary, Content, Glyphs, Metric, Paragraph};

impl Typewriter {
    /// Use ordinary TeX breaks for a relative path with several evenly
    /// spaced hyphens. Keep URL breakpoints for prefixes ending in '/',
    /// paths with too few breaks, and long runs of typewriter text.
    pub fn hyphenated_path(text: &str) -> bool {
        text.contains('/')
            && !text.ends_with('/')
            && text.matches('-').count() >= 2
            && text
                .bytes()
                .all(|c| c.is_ascii_alphanumeric() || matches!(c, b'/' | b'-'))
            && text.split('-').all(|s| !s.is_empty() && s.len() <= 24)
    }

    pub fn private_identifier(text: &str) -> bool {
        text.starts_with('_')
            && text.len() <= 48
            && text.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
    }

    /// Prefix that can be typeset with URL break points. Keep a private
    /// function name intact unless its length alone needs a line break.
    pub fn identifier(text: &str) -> Option<&str> {
        let first = text.split_ascii_whitespace().next()?;
        if !text.starts_with(first) || Self::private_identifier(text) || Self::hyphenated_path(text)
        {
            return None;
        }
        let slice = first.len() >= 16
            && first.ends_with(']')
            && first
                .split_once('[')
                .is_some_and(|(name, args)| !name.is_empty() && args.contains(','));
        ((first.len() >= 16 && first.contains(['/', '_', '.'])
            || slice
            || first.len() >= 14 && first.contains(':') && !first.starts_with(':'))
            && first.bytes().all(|c| {
                c.is_ascii_alphanumeric() || b"./_:-".contains(&c) || slice && b"[]+,".contains(&c)
            }))
        .then_some(first)
    }
}

// url.sty puts the token in math mode. xurl additionally gives letters
// and numbers the binary class. TeX demotes a binary after a binary,
// relation or opening atom, before a relation and at either end.
fn breaks(token: &str, extended: bool) -> impl Iterator<Item = (u8, bool, bool)> + '_ {
    let mut prev = false;
    token.bytes().enumerate().map(move |(i, c)| {
        if !extended {
            return (c, matches!(c, b'/' | b'_' | b'.' | b':' | b','), false);
        }
        let next = token.as_bytes().get(i + 1);
        let cut = c == b':'
            || (i > 0
                && !prev
                && token.as_bytes()[i - 1] != b'['
                && !matches!(next, None | Some(b':'))
                && (c.is_ascii_alphanumeric() || b"/_.,+]".contains(&c)));
        let space = prev || cut;
        prev = cut;
        (c, cut, space)
    })
}

pub(super) fn extend(
    p: &Paragraph,
    g: &Glyphs,
    points: &mut Vec<Boundary>,
    metrics: &mut [Metric],
    scale: f32,
    em: &impl Fn(usize) -> f64,
) {
    let Some(mono) = p.composition.mono else {
        return;
    };
    if p.composition.listing_line.is_some() {
        return;
    }
    let mut extra = vec![];
    let mut adjusted = false;
    for (i, run) in p.runs.iter().enumerate() {
        if run.typewriter()
            || !matches!(run.content, Content::Text)
            || mono.resize(run.face, 10.).is_none()
        {
            continue;
        }
        let end = p.runs.get(i + 1).map_or(p.text.len(), |next| next.start);
        let content = &p.text[run.start..end];
        let Some(token) = Typewriter::identifier(content) else {
            continue;
        };
        for (pos, (c, cut, stretch)) in breaks(token, p.xurl).enumerate() {
            if stretch
                && pos > 0
                && let Some(at) = g.boundary(run.start + pos)
                && at > 0
                && at <= metrics.len()
            {
                // \Urlmuskip is zero plus one mu in xurl.
                metrics[at - 1].after.stretch += em(at - 1) / 18.;
                adjusted = true;
            }
            if (!cut && !matches!(c, b'-' | b',')) || pos == 0 || pos + 1 == token.len() {
                continue;
            }
            let byte = run.start + pos + 1;
            if let Some(at) = g.boundary(byte)
                && at > 0
                && at < metrics.len()
            {
                // url.sty assigns relation and binary-operator penalties
                // to punctuation. A hyphen belongs to the path itself.
                // Keep its existing break only as an overflow fallback.
                let penalty = if !cut {
                    10_000.
                } else if c == b':' {
                    500.
                } else {
                    700.
                };
                metrics[at].penalty = metrics[at].penalty.max(penalty * penalty);
                // \set@mathnolig appends an empty subscript to chars
                // on the verbatim no-ligatures list, leaving scriptspace.
                if matches!(c, b'-' | b',') {
                    metrics[at - 1].after.width += f64::from(0.5 * super::super::PT / scale);
                    adjusted = true;
                }
                if cut || c == b'-' {
                    extra.push((byte, at, c));
                }
            }
        }
    }
    if adjusted {
        super::accumulate(metrics);
    }
    if extra.is_empty() {
        return;
    }
    let mut merged = Vec::with_capacity(points.len() + extra.len());
    let mut cuts = extra.into_iter().peekable();
    let mut start = 0;
    for mut point in points.drain(..) {
        while let Some((byte, at, c)) = cuts.next_if(|&(byte, _, _)| byte <= point.byte) {
            if byte == point.byte && c == b'-' {
                point.hyphenated = false;
            } else if c != b'-' && byte > start && byte < point.byte && byte <= point.visible_byte {
                merged.push(Boundary {
                    end: at,
                    visible: at,
                    byte,
                    visible_byte: byte,
                    ..Boundary::default()
                });
            }
        }
        start = point.byte;
        merged.push(point);
    }
    *points = merged;
}

#[test]
fn extended_url_spacing_follows_the_math_classes() {
    let points = breaks("ab:cd-ef_g.h", true).collect::<Vec<_>>();
    let at = |cut: bool| {
        points
            .iter()
            .enumerate()
            .filter_map(|(i, &(_, c, s))| (if cut { c } else { s }).then_some(i))
            .collect::<Vec<_>>()
    };
    assert_eq!(at(true), [2, 4, 6, 8, 10]);
    assert_eq!(at(false), (2..12).collect::<Vec<_>>());
}

#[test]
fn explicit_breaks_preserve_the_source_token_and_the_suffix() {
    for word in [
        "module.function_name",
        "path/with/sub/file.py",
        "long-and-split/prefix/",
        "long/path/to-a/section",
        "projects/first-path/abcdefghijklmnopqrstuvwxyz-end",
        "lemma:main-proof",
        "locally_linear_embedding",
        "vectors[:,1:m+1]",
    ] {
        let text = format!("{word} (line 7)");
        assert_eq!(Typewriter::identifier(&text), Some(word));
    }
    for word in [
        "_private_helper_function",
        "books/lecture-notes/week-one/outline",
        "label",
        "under_score",
        " a/path/to/source/code.tex",
        r"name.\evil{command}",
    ] {
        assert_eq!(Typewriter::identifier(word), None);
    }
}
