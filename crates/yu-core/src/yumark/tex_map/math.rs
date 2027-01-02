//! Optional formula index in version 1 maps. All positions refer to the
//! original buffers, including the generated declarations before the body.
use super::digest;
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::collections::BTreeMap;

#[derive(Default, Serialize, Deserialize)]
pub(crate) struct Math {
    pub definitions: Vec<Definition>,
    pub formulas: Vec<Formula>,
}

#[derive(Serialize, Deserialize)]
pub(crate) struct Definition {
    pub name: String,
    pub yu_name: String,
    pub arity: u8,
    #[serde(flatten)]
    pub span: Span,
    pub uses: Vec<Usage>,
}

#[derive(Serialize, Deserialize)]
pub(crate) struct Formula {
    pub item: usize,
    pub kind: String,
    #[serde(flatten)]
    pub span: Span,
    pub uses: Vec<Usage>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reason: Option<String>,
}

#[derive(Serialize, Deserialize)]
pub(crate) struct Usage {
    /// Original declaration when the call was lowered directly to inner(a,b).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub inner: Option<[usize; 2]>,
    /// Literal declaration of a one-letter font alias rendered in place.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub alphabet: Option<[usize; 2]>,
    /// A direct call to a native function, e.g. a wrapper for absolute value.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub native: Option<[usize; 2]>,
    pub name: String,
    #[serde(flatten)]
    pub span: Span,
}

#[derive(Serialize, Deserialize)]
pub(crate) struct Span {
    pub start: usize,
    pub end: usize,
    pub yu_start: usize,
    pub yu_end: usize,
}

impl Math {
    pub fn finish(mut self, body_offset: usize) -> Value {
        for f in &mut self.formulas {
            f.span.shift(body_offset);
            for u in &mut f.uses {
                u.span.shift(body_offset);
            }
        }
        let mut index = json!(self);
        index["revision"] = json!(revision(&mut index));
        index
    }
}

fn revision(index: &mut Value) -> String {
    index.sort_all_objects();
    digest(&index.to_string())
}

impl Span {
    fn shift(&mut self, offset: usize) {
        self.yu_start += offset;
        self.yu_end += offset;
    }
    fn valid(&self, tex: &str, yu: &str) -> bool {
        self.start < self.end
            && self.yu_start < self.yu_end
            && tex.get(self.start..self.end).is_some()
            && yu.get(self.yu_start..self.yu_end).is_some()
    }
    fn contains(&self, other: &Self) -> bool {
        self.start <= other.start
            && other.end <= self.end
            && self.yu_start <= other.yu_start
            && other.yu_end <= self.yu_end
    }
}

pub(super) fn verify(
    index: &Value,
    items: &[Value],
    tex: &str,
    yu: &str,
) -> Result<(), &'static str> {
    let mut value = index.clone();
    let expected = value
        .as_object_mut()
        .and_then(|v| v.remove("revision"))
        .ok_or("missing math revision")?;
    if expected != revision(&mut value) {
        return Err("math index changed");
    }
    let data: Math = serde_json::from_value(value).map_err(|_| "invalid math index")?;
    let blocks = items
        .iter()
        .map(Span::deserialize)
        .collect::<Result<Vec<_>, _>>()
        .map_err(|_| "invalid map offset")?;
    let mut known = BTreeMap::new();
    let mut aliases = super::super::tex_draft::direct_declarations(&tex[..blocks[0].start]);
    // Older maps emitted a function even for direct aliases.
    for d in &data.definitions {
        if d.yu_name == format!("texm{}", d.name)
            || aliases.get(d.name.as_str()).is_some_and(|alias| alias.call)
        {
            aliases.remove(d.name.as_str());
        }
    }
    let mut last = 0;
    let mut ranges = Vec::new();
    for d in &data.definitions {
        let span = &d.span;
        let param = if d.arity == 1 { " arg" } else { "" };
        if !span.valid(tex, yu)
            || span.end > blocks[0].start
            || span.yu_start < last
            || span.yu_end > blocks[0].yu_start
            || d.name.is_empty()
            || !d.name.bytes().all(|b| b.is_ascii_alphabetic())
            || d.arity > 1
            || (d.yu_name != super::super::tex_draft::macro_name(&d.name, d.arity)
                && d.yu_name != super::super::tex_draft::previous_macro_name(&d.name, d.arity)
                && d.yu_name != format!("texm{}", d.name))
            || !tex[span.start..span.end]
                .strip_prefix('\\')
                .and_then(|s| s.split_once('\\'))
                .is_some_and(|(_, body)| {
                    body.strip_prefix(&d.name)
                        .is_some_and(|tail| !tail.starts_with(|c: char| c.is_ascii_alphabetic()))
                })
            || !tex[span.start..span.end].ends_with('}')
            || !yu[span.yu_start..span.yu_end]
                .strip_prefix(&format!("my {}{param} = ", d.yu_name))
                .is_some_and(|body| {
                    body.starts_with("'$") && body.ends_with('$')
                        || d.arity == 1
                            && body.starts_with("highlight {")
                            && body.ends_with("} arg")
                            && d.uses.is_empty()
                })
        {
            return Err("invalid math declaration");
        }
        verify_uses(span, &d.uses, &known, &aliases, tex, yu, blocks[0].start)?;
        if known
            .insert(d.yu_name.as_str(), (d.name.as_str(), d.arity))
            .is_some()
        {
            return Err("duplicate math declaration");
        }
        ranges.push((span.start, span.end));
        last = span.yu_end;
    }
    ranges.sort_unstable();
    if ranges.windows(2).any(|w| w[0].1 > w[1].0) {
        return Err("overlapping math declarations");
    }
    let mut prev = 0;
    for f in &data.formulas {
        let span = &f.span;
        if !span.valid(tex, yu)
            || !blocks.get(f.item).is_some_and(|b| b.contains(span))
            || span.start < prev
            || span.yu_start < last
            || f.reason
                .as_ref()
                .is_some_and(|r| r.trim().is_empty() || !f.uses.is_empty())
        {
            return Err("invalid formula span");
        }
        let original = &tex[span.start..span.end];
        let output = &yu[span.yu_start..span.yu_end];
        let pair = |a: &str, b: &str| original.starts_with(a) && original.ends_with(b);
        let markers = match f.kind.as_str() {
            "inline" => pair("$", "$") && !original.starts_with("$$") || pair(r"\(", r"\)"),
            "subequations" => pair(r"\begin{subequations}", r"\end{subequations}"),
            "display" => {
                pair("$$", "$$") || pair(r"\[", r"\]") || pair(r"\begin{align*}", r"\end{align*}")
            }
            "equation" => {
                original
                    .strip_prefix(r"\begin")
                    .is_some_and(|s| s.trim_start().starts_with("{equation}"))
                    && original.ends_with(r"\end{equation}")
            }
            _ => false,
        };
        if !markers {
            return Err("invalid TeX formula delimiters");
        }
        if f.reason.is_none() {
            let marker = if f.kind == "inline" { "$" } else { "$$" };
            if !output.starts_with(marker)
                || !output.ends_with(marker)
                || f.kind == "inline" && output.starts_with("$$")
                || f.kind == "subequations" && !output.starts_with("$$::")
            {
                return Err("invalid Yumark formula delimiters");
            }
            verify_uses(span, &f.uses, &known, &aliases, tex, yu, blocks[0].start)?;
        }
        prev = span.end;
        last = span.yu_end;
    }
    Ok(())
}

fn verify_uses(
    owner: &Span,
    uses: &[Usage],
    known: &BTreeMap<&str, (&str, u8)>,
    aliases: &BTreeMap<&str, super::super::tex_draft::Alias>,
    tex: &str,
    yu: &str,
    preamble_end: usize,
) -> Result<(), &'static str> {
    let output = &yu[owner.yu_start..owner.yu_end];
    // Match generated names in formula order. A quoted text atom is
    // opaque, even when its contents look exactly like a macro call.
    let mut quoted = false;
    let mut sites = output.char_indices().filter_map(|(i, ch)| {
        if ch == '"' {
            quoted = !quoted;
        }
        if quoted || !ch.is_ascii_alphabetic() || output[..i].ends_with(char::is_alphanumeric) {
            return None;
        }
        let rest = &output[i..];
        let (name, tail) = rest.split_at(rest.bytes().take_while(u8::is_ascii_alphabetic).count());
        (rest.starts_with("inner(")
            || known.get(name).is_some_and(|&(_, arity)| {
                if arity == 0 {
                    output[..i].ends_with('\\') && tail.starts_with(';')
                } else {
                    tail.starts_with('(')
                }
            }))
        .then_some(owner.yu_start + i)
    });
    let mut atoms = tex[owner.start..owner.end]
        .split_inclusive('\n')
        .scan(owner.start, |line_start, line| {
            let start = *line_start;
            *line_start += line.len();
            let end = line
                .match_indices('%')
                .find(|(at, _)| {
                    line.as_bytes()[..*at]
                        .iter()
                        .rev()
                        .take_while(|&&b| b == b'\\')
                        .count()
                        % 2
                        == 0
                })
                .map_or(line.len(), |(at, _)| at);
            Some((start, &line[..end]))
        })
        .flat_map(|(start, line)| {
            line.match_indices('\\').filter_map(move |(i, _)| {
                let tail = &line[i + 1..];
                let name = &tail[..tail.bytes().take_while(u8::is_ascii_alphabetic).count()];
                (aliases.contains_key(name)
                    && line[..i].bytes().rev().take_while(|&b| b == b'\\').count() % 2 == 0)
                    .then_some(start + i)
            })
        });
    let mut last = (owner.start, owner.yu_start);
    for u in uses {
        let s = &u.span;
        if !owner.contains(s)
            || !s.valid(tex, yu)
            || s.start < last.0
            || s.yu_start < last.1
            || tex[s.start..s.end] != format!("\\{}", u.name)
            || tex[s.end..].starts_with(|c: char| c.is_ascii_alphabetic())
        {
            return Err("invalid math usage");
        }
        let callee = &yu[s.yu_start..s.yu_end];
        if let Some(range) = u.alphabet.or(u.native) {
            let call = u.native.is_some();
            if u.inner.is_some()
                || (call && (u.alphabet.is_some() || !yu[s.yu_end..].starts_with('(')))
                || atoms.next() != Some(s.start)
                || aliases.get(u.name.as_str()).is_none_or(|alias| {
                    range != alias.declaration
                        || call != alias.call
                        || (alias.spelling != callee.trim()
                            // Keep accepting abs(...) from maps made before
                            // scalable absolute values preserved their bars.
                            && !((alias.fixed_abs && callee == "fixed"
                                || alias.scalable_abs && callee == "lr")
                                && yu[s.yu_end..owner.yu_end].starts_with("(| ")))
                })
            {
                return Err(if call {
                    "invalid native math declaration"
                } else {
                    "invalid math alphabet declaration"
                });
            }
        } else if let Some([start, end]) = u.inner {
            if end > preamble_end
                || callee != "inner"
                || !tex
                    .get(start..end)
                    .is_some_and(|decl| super::super::tex_draft::inner_decl(decl, &u.name))
            {
                return Err("invalid inner product declaration");
            }
        } else if known
            .get(callee)
            .is_none_or(|&(original, _)| u.name != original)
        {
            return Err("invalid math usage");
        }
        if u.alphabet.is_none()
            && u.native.is_none()
            && (sites.next() != Some(s.yu_start)
                || yu[s.yu_end..].starts_with(char::is_alphanumeric))
        {
            return Err("invalid math usage");
        }
        last = (s.end, s.yu_end);
    }
    if sites.next().is_some() || atoms.next().is_some() {
        return Err("missing math usage");
    }
    Ok(())
}
