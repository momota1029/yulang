//! A subequations parent and its rows form one native display. Scan the
//! row labels before translating any math, so that forward and mutual
//! references use the same names as ordinary equations.
use super::super::{Labels, scan::group};
use super::{End, Formula, Target, Translation};

pub(in super::super) struct Row<'a> {
    pub key: Option<&'a str>,
    range: std::ops::Range<usize>,
}

// Accept either placement of a row label without splicing the input.
// Keeping a slice of the original buffer preserves macro-use offsets.
pub(in super::super) fn label(s: &str) -> (Option<&str>, &str) {
    let s = s.trim();
    if let Some((k, tail)) = s.strip_prefix(r"\label").and_then(|t| group(t, '{', '}')) {
        return (Some(k), tail.trim());
    }
    if let Some((body, rest)) = s.rsplit_once(r"\label")
        && !body.ends_with('\\')
        && let Some((k, "")) = group(rest, '{', '}')
    {
        return (Some(k), body.trim_end());
    }
    (None, s)
}

pub(in super::super) fn rows<'a>(s: &'a str) -> Option<Vec<Row<'a>>> {
    if s.len() > 4096 {
        return None;
    }
    let mut rows = Vec::new();
    let mut push = |row: &'a str| {
        let (key, body) = label(row);
        if body.is_empty() || body.starts_with(['[', '*']) || key == Some("") {
            return None;
        }
        let start = body.as_ptr() as usize - s.as_ptr() as usize;
        rows.push(Row {
            key,
            range: start..start + body.len(),
        });
        Some(())
    };
    let s = s.trim();
    if s.starts_with(r"\begin{equation}") {
        let mut rest = s;
        while !rest.is_empty() {
            let (row, after) = rest
                .strip_prefix(r"\begin{equation}")?
                .split_once(r"\end{equation}")?;
            push(row)?;
            rest = after.trim_start();
        }
    } else {
        let mut rest = ["align", "gather"].into_iter().find_map(|env| {
            s.strip_prefix(&format!(r"\begin{{{env}}}"))?
                .strip_suffix(&format!(r"\end{{{env}}}"))
        })?;
        // A row break in a matrix or a grouped argument is not an
        // outer alignment separator. Leave nested math to the parser.
        let mut nested = 0usize;
        let mut scan = rest;
        while let Some(i) = scan.find(['\\', '{', '%']) {
            scan = &scan[i..];
            if scan.starts_with('{') {
                scan = group(scan, '{', '}')?.1;
            } else if scan.starts_with('%') {
                scan = scan.split_once('\n')?.1;
            } else if let Some(tail) = scan.strip_prefix(r"\\") {
                if nested == 0 {
                    push(&rest[..rest.len() - scan.len()])?;
                    rest = tail;
                }
                scan = tail;
            } else if let Some(tail) = scan.strip_prefix(r"\begin{") {
                nested += 1;
                scan = tail;
            } else if let Some(tail) = scan.strip_prefix(r"\end{") {
                nested = nested.checked_sub(1)?;
                scan = tail;
            } else {
                scan = &scan[1..];
                scan = &scan[scan.chars().next()?.len_utf8()..];
            }
        }
        if nested != 0 {
            return None;
        }
        if !rest.trim().is_empty() {
            push(rest)?;
        }
    }
    (!rows.is_empty()).then_some(rows)
}

pub(in super::super) fn translate(
    s: &str,
    rows: &[Row<'_>],
    labels: &Labels<'_>,
    lookup: &mut dyn FnMut(&str) -> Result<Option<Target>, String>,
) -> Result<Translation, String> {
    for cmd in ["begin", "end", "label"] {
        if lookup(cmd)?.is_some() {
            return Err(format!("shadowed subequations command: {cmd}"));
        }
    }
    let mut p = Formula {
        s,
        at: 0,
        tall_operators: 0,
        inside_abs: false,
        parameter: false,
        labels,
        lookup,
        out: Translation::default(),
    };
    for (i, row) in rows.iter().enumerate() {
        if i != 0 {
            p.emit(" \\\n");
        }
        p.s = &s[..row.range.end];
        p.at = row.range.start;
        p.row(End::Aligned, 0)?;
        if !p.rest().is_empty() {
            return Err("incomplete subequation".into());
        }
        if let Some(key) = row.key {
            let id = labels
                .get(key)
                .and_then(Option::as_ref)
                .ok_or("ambiguous subequation label")?;
            p.emit(&format!(r#" \label("{id}")"#));
        }
    }
    Ok(p.out)
}
