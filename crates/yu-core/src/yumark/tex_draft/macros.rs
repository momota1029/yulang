//! Closed, literal declarations only. Resolve dependencies lazily and emit
//! only the transitive closure of calls in successfully converted formulas.
mod pattern;
use super::super::tex_map::math::{Definition, Formula, Span, Usage};
use super::{
    formula::{self, Target, Translation},
    scan::{group, literal_environment},
};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Default)]
pub(super) struct Catalog<'a> {
    declarations: BTreeMap<&'a str, Result<Decl<'a>, String>>,
    colors: BTreeMap<&'a str, Option<[u8; 3]>>,
    cache: BTreeMap<String, Result<Translation, String>>,
    active: BTreeSet<String>,
    costs: BTreeMap<String, (usize, usize)>,
    order: Vec<String>,
}

#[derive(Clone, Copy)]
struct Decl<'a> {
    start: usize,
    end: usize,
    at: usize,
    body: &'a str,
    arity: u8,
    operator: bool,
}

impl<'a> Catalog<'a> {
    pub fn read(preamble: &'a str) -> Self {
        let mut catalog = Self::default();
        let mut end = 0;
        let mut verbatim = None;
        let mut scope = Scope::default();
        for physical in preamble.split_inclusive('\n') {
            end += physical.len();
            let mut line = physical.trim_start();
            if let Some(name) = verbatim {
                if line
                    .strip_prefix(r"\end")
                    .and_then(|s| group(s, '{', '}'))
                    .is_some_and(|(n, _)| n == name)
                {
                    verbatim = None;
                }
                continue;
            }
            if let Some((name, _)) = line
                .strip_prefix(r"\begin")
                .and_then(|s| group(s, '{', '}'))
                && literal_environment(name)
            {
                verbatim = Some(name);
                continue;
            }
            let global = scope.groups == 0 && scope.conditionals == 0;
            scope.observe(line);
            loop {
                if let Some(tail) = catalog.read_color(line, global) {
                    line = tail.trim_start();
                    continue;
                }
                let Some((name, decl, tail)) = declaration(line, end) else {
                    break;
                };
                // Keep observing each physical line for nested definitions.
                // Only extend an incomplete, braced body, and borrow the
                // source directly so usage offsets still include comments.
                let decl = if global && decl.is_err() && scope.groups > 0 && tail.is_empty() {
                    let start = end - line.len();
                    let limit = preamble.floor_char_boundary((end + 4096).min(preamble.len()));
                    match declaration(&preamble[start..limit], limit) {
                        Some((key, Ok(d), _)) if key == name && d.at <= end && d.end > end => Ok(d),
                        _ => decl,
                    }
                } else if global {
                    decl
                } else {
                    Err(format!("unsupported macro: \\{name}"))
                };
                catalog
                    .declarations
                    .entry(name)
                    .and_modify(|d| *d = Err(format!("ambiguous macro: \\{name}")))
                    .or_insert(decl);
                line = tail.trim_start();
            }
        }
        catalog
    }

    pub fn declared(&self, name: &str) -> bool {
        self.declarations.contains_key(name)
    }

    pub fn equation(&mut self, s: &str, labels: &super::Labels<'_>) -> Result<Translation, String> {
        // Retain a two-column aligned as a named box. A wider
        // alignment still needs the original multi-pair display syntax.
        match self.translate(s, labels) {
            Err(reason) if s.starts_with(r"\begin{aligned}") => {
                self.alignment(s, "aligned", labels).map_err(|_| reason)
            }
            result => result,
        }
    }

    pub fn branches(
        &mut self,
        s: &str,
        rows: &[formula::branches::Row<'_>],
        labels: &super::Labels<'_>,
    ) -> Result<Translation, String> {
        let mut body =
            formula::branches::translate(s, rows, labels, &mut |name| self.lookup(name))?;
        self.check_calls(s, &mut body)?;
        Ok(body)
    }

    pub fn alignment(
        &mut self,
        s: &str,
        env: &str,
        labels: &super::Labels<'_>,
    ) -> Result<Translation, String> {
        let mut body = formula::ams::aligned(s, env, labels, &mut |name| self.lookup(name))?;
        self.check_calls(s, &mut body)?;
        Ok(body)
    }

    pub fn translate(
        &mut self,
        s: &str,
        labels: &super::Labels<'_>,
    ) -> Result<Translation, String> {
        let mut body = formula::translate_in(s, false, labels, &mut |name| self.lookup(name))?;
        self.check_calls(s, &mut body)?;
        Ok(body)
    }

    // A TeX argument is token substitution. A Yumark argument becomes
    // one math value. In #1^2, for example, {a+b} must not turn into (a+b)^2.
    // Bound the transitive cost even for previously cached, shared branches.
    fn check_calls(&self, source: &str, out: &mut Translation) -> Result<(usize, usize), String> {
        let mut depth = 0;
        let mut bytes = out.text.len();
        for u in &out.uses {
            if u.inner.is_some() || u.alphabet.is_some() {
                continue;
            }
            let body = self.cache[&u.name].as_ref().unwrap();
            out.ams.extend(&body.ams);
            out.normalized_size |= body.normalized_size;
            let (d, n) = self.costs[&u.name];
            depth = depth.max(d + 1);
            bytes = bytes.saturating_add(n);
            if depth > 16 || bytes > 65536 {
                return Err("math limit".into());
            }
            if body.needs_single_token
                && let Some((arg, _)) = group(&source[u.end..], '{', '}')
                && arg.trim().len() != 1
                && !arg
                    .trim()
                    .strip_prefix('\\')
                    .is_some_and(|s| s.bytes().all(|b| b.is_ascii_alphabetic()))
            {
                return Err(format!("ambiguous argument: \\{}", u.name));
            }
        }
        Ok((depth, bytes))
    }

    fn lookup(&mut self, name: &str) -> Result<Option<Target>, String> {
        let Some(decl) = self.declarations.get(name) else {
            return Ok(None);
        };
        let decl = decl.clone()?;
        let target = match decl.arity {
            0 => Target::Value,
            1 => Target::Unary,
            2 if self.inner(decl.body) => return Ok(Some(Target::Inner([decl.start, decl.end]))),
            _ => return Err(format!("unsupported macro: \\{name}")),
        };
        let resolved = |t: &Translation| {
            Some(
                if decl.arity == 0
                    && !decl.operator
                    && t.uses.is_empty()
                    && alphabet(decl.body).is_some()
                {
                    Target::Alphabet([decl.start, decl.end], t.text.clone())
                } else if let Some(head) = native_wrapper(name, &decl, t) {
                    let range = [decl.start, decl.end];
                    if t.text == FIXED_ABS {
                        Target::FixedAbs(range)
                    } else if t.text == SCALABLE_ABS {
                        Target::ScalableAbs(range)
                    } else {
                        Target::Native(range, head.to_owned())
                    }
                } else if t.highlight {
                    Target::Highlight
                } else if t.has_tall_atoms {
                    // Preserve the effect on surrounding fences across
                    // aliases without inlining the body at each call.
                    Target::Tall {
                        arity: decl.arity,
                        powers: t.constant_powers,
                    }
                } else if decl.arity == 0 {
                    t.constant_target()
                } else {
                    target.clone()
                },
            )
        };
        if let Some(result) = self.cache.get(name) {
            return result.as_ref().map(resolved).map_err(Clone::clone);
        }
        if self.active.len() >= 16 {
            return Err("math limit".into());
        }
        if !self.active.insert(name.to_owned()) {
            return Err(format!("cyclic macro: \\{name}"));
        }
        let translated = if decl.arity == 1
            && let Some(text) = self.highlight(decl.body)
        {
            Ok(Translation {
                text,
                highlight: true,
                ams: ["highlight"].into(),
                ..Translation::default()
            })
        } else if decl.operator {
            operator(decl.body).ok_or_else(|| format!("unsupported macro: \\{name}"))
        } else {
            formula::translate(decl.body, decl.arity == 1, &mut |n| self.lookup(n))
        };
        self.active.remove(name);
        let translated = translated.and_then(|mut t| {
            let cost = self.check_calls(decl.body, &mut t)?;
            if decl.arity == 0 {
                t.constant_powers = formula::Powers::of(&t.text, &t.uses);
            }
            self.costs.insert(name.to_owned(), cost);
            Ok(t)
        });
        if translated.is_ok() {
            self.order.push(name.to_owned());
        }
        let result = translated.as_ref().map(resolved).map_err(Clone::clone);
        self.cache.insert(name.to_owned(), translated);
        result
    }

    pub fn emit(&self, out: &mut String, formulas: &[Formula]) -> Vec<Definition> {
        let mut needed: BTreeSet<_> = formulas
            .iter()
            .flat_map(|f| {
                f.uses
                    .iter()
                    .filter(|u| u.alphabet.is_none() && u.native.is_none())
                    .map(|u| u.name.as_str())
            })
            .collect();
        for name in self.order.iter().rev() {
            if needed.contains(name.as_str()) {
                let body = self.cache[name].as_ref().unwrap();
                needed.extend(
                    body.uses
                        .iter()
                        .filter(|u| u.alphabet.is_none() && u.native.is_none())
                        .map(|u| u.name.as_str()),
                );
            }
        }
        let mut defs = vec![];
        for name in &self.order {
            if !needed.contains(name.as_str()) {
                continue;
            }
            let body = self.cache[name].as_ref().unwrap();
            let d = self.declarations[name.as_str()].as_ref().unwrap();
            let yu_start = out.len();
            let yu_name = macro_name(name, d.arity);
            let arg = if d.arity == 1 { " arg" } else { "" };
            out.push_str(&format!("my {yu_name}{arg} = "));
            if !body.highlight {
                out.push_str("'$");
            }
            let uses = usages(body, d.at, out.len());
            out.push_str(&body.text);
            if !body.highlight {
                out.push('$');
            }
            defs.push(Definition {
                name: name.clone(),
                yu_name,
                arity: d.arity,
                uses,
                span: Span {
                    start: d.start,
                    end: d.end,
                    yu_start,
                    yu_end: out.len(),
                },
            });
            out.push('\n');
        }
        defs
    }
}

pub(super) fn usages(body: &Translation, at: usize, yu: usize) -> Vec<Usage> {
    body.uses
        .iter()
        .map(|u| Usage {
            name: u.name.clone(),
            inner: u.inner,
            alphabet: u.alphabet,
            native: u.native,
            span: Span {
                start: at + u.start,
                end: at + u.end,
                yu_start: yu + u.yu_start,
                yu_end: yu + u.yu_end,
            },
        })
        .collect()
}

fn operator(body: &str) -> Option<Translation> {
    let (name, suffix) = body
        .split_once('_')
        .map_or((body, ""), |(name, _)| (name, &body[name.len()..]));
    if name.is_empty()
        || !name.bytes().all(|b| b.is_ascii_alphanumeric())
        || !(suffix.is_empty() || suffix.len() == 2 && suffix.as_bytes()[1].is_ascii_digit())
    {
        return None;
    }
    Some(Translation {
        text: format!("op(\"{name}\"){suffix}"),
        ..Translation::default()
    })
}

// Do not hoist a line inside a braced argument or a conditional into
// a global definition. No attempt is made to evaluate the condition.
#[derive(Default)]
struct Scope {
    groups: usize,
    conditionals: usize,
}

impl Scope {
    fn observe(&mut self, line: &str) {
        let mut iter = line.chars().peekable();
        while let Some(c) = iter.next() {
            match c {
                '%' => break,
                '{' => self.groups += 1,
                '}' => self.groups = self.groups.saturating_sub(1),
                '\\' => {
                    if !iter.peek().is_some_and(char::is_ascii_alphabetic) {
                        iter.next();
                        continue;
                    }
                    let mut name = String::new();
                    while let Some(c) = iter.next_if(char::is_ascii_alphabetic) {
                        name.push(c);
                    }
                    if name == "begingroup" {
                        self.groups += 1;
                    } else if self.groups == 0 {
                        match name.as_str() {
                            "fi" => self.conditionals = self.conditionals.saturating_sub(1),
                            "if" | "iftrue" | "iffalse" | "ifx" | "ifnum" | "ifdim"
                            | "ifdefined" | "ifcase" | "ifcsname" => self.conditionals += 1,
                            _ => {}
                        }
                    } else if name == "endgroup" {
                        self.groups -= 1;
                    }
                }
                _ => {}
            }
        }
    }
}

// A known but unsupported redefinition must shadow a built-in spelling.
// The declaration and its body are slices of the original input.
fn declaration(line: &str, end: usize) -> Option<(&str, Result<Decl<'_>, String>, &str)> {
    let s = line.strip_prefix('\\')?;
    let (cmd, tail) = s.split_at(s.bytes().take_while(u8::is_ascii_alphabetic).count());
    let operator = cmd == "DeclareMathOperator";
    if !matches!(
        cmd,
        "newcommand"
            | "renewcommand"
            | "DeclareMathOperator"
            | "providecommand"
            | "def"
            | "let"
            | "gdef"
    ) {
        return None;
    }
    let tail = tail.strip_prefix('*').unwrap_or(tail).trim_start();
    let (key, rest) = if tail.starts_with('{') {
        group(tail, '{', '}')?
    } else {
        let n = tail
            .strip_prefix('\\')?
            .bytes()
            .take_while(u8::is_ascii_alphabetic)
            .count();
        if n == 0 && tail.len() > 1 {
            tail.split_at(1 + tail[1..].chars().next()?.len_utf8())
        } else {
            tail.split_at(1 + n)
        }
    };
    let name = key.trim().strip_prefix('\\')?;
    // A control symbol shadows its built-in even though it cannot become
    // a Yumark identifier. Consume its body so the next definition on the
    // same physical line is still visible.
    let symbol = matches!(name, "," | "|" | "#" | "{" | "}");
    if !symbol && (name.is_empty() || !name.bytes().all(|b| b.is_ascii_alphabetic())) {
        return None;
    }
    let unsupported = || Err(format!("unsupported macro: \\{name}"));
    let (count, rest) = group(rest, '[', ']').unwrap_or(("0", rest));
    let Some((body, after)) = group(rest, '{', '}') else {
        return Some((name, unsupported(), ""));
    };
    let decl = if body.len() > 4096 || name.len() > 128 {
        Err("math limit".into())
    } else if symbol
        || !matches!(count, "0" | "1" | "2")
        || !matches!(cmd, "newcommand" | "renewcommand" | "DeclareMathOperator")
        || operator && (count != "0" || s[cmd.len()..].starts_with('*'))
    {
        unsupported()
    } else {
        Ok(Decl {
            start: end - line.len(),
            end: end - after.len(),
            at: end - after.len() - 1 - body.len(),
            body,
            arity: count.as_bytes()[0] - b'0',
            operator,
        })
    };
    Some((name, decl, after))
}

// Single-letter variables are never calls in Yumark. Retain the author's
// original names elsewhere unless they collide with syntax, a built-in
// operator or the parameter 'arg'. Reserve the suffix too, so the renaming
// stays injective even for simultaneous declarations like \F and \FFn.
pub(in super::super) fn macro_name(name: &str, arity: u8) -> String {
    if arity == 1 && yu_syntax::yumark_math_builtin(name) {
        return format!("{name}Fn");
    }
    previous_macro_name(name, arity)
}

// Maps created before all native function names were reserved are still readable.
pub(in super::super) fn previous_macro_name(name: &str, arity: u8) -> String {
    if arity == 1 && name.len() == 1
        || name.ends_with("Fn")
        || matches!(
            name,
            "my" | "pub"
                | "our"
                | "use"
                | "as"
                | "type"
                | "struct"
                | "enum"
                | "let"
                | "if"
                | "else"
                | "case"
                | "while"
                | "for"
                | "return"
                | "true"
                | "false"
                | "and"
                | "or"
                | "not"
                | "in"
                | "fn"
                | "arg"
                | "nil"
                | "just"
                | "inner"
                | "lr"
                | "op"
                | "sqrt"
                | "root"
                | "frac"
                | "dfrac"
                | "tfrac"
                | "binom"
                | "brack"
                | "pmod"
                | "pod"
                | "modulo"
                | "dbinom"
                | "tbinom"
                | "overset"
                | "underset"
                | "check"
                | "acute"
                | "grave"
                | "dot"
                | "ddot"
                | "dddot"
                | "ddddot"
                | "breve"
                | "ring"
                | "italic"
                | "normal"
                | "upright"
                | "cancel"
                | "bold"
                | "cal"
                | "bb"
                | "scr"
                | "frak"
                | "sans"
                | "mono"
                | "bar"
                | "hat"
                | "arrow"
                | "boxed"
                | "display"
                | "inline"
                | "script"
                | "scriptscript"
                | "stackon"
                | "highlight"
                | "underline"
                | "overline"
                | "widehat"
                | "widetilde"
                | "stack"
                | "substack"
                | "subarray"
                | "mat"
                | "cases"
                | "rcases"
                | "aligned"
                | "split"
                | "array"
                | "colspan"
                | "rowgap"
                | "grid"
                | "paper"
                | "span"
                | "rows"
                | "title"
                | "author"
                | "chapter"
                | "heading"
                | "link"
                | "label"
                | "numbered"
                | "notag"
                | "tag"
                | "tag_plain"
                | "intertext"
                | "cite"
                | "ref"
                | "table"
                | "row"
                | "slide"
                | "item"
                | "fragment"
                | "language"
        )
    {
        format!("{name}Fn")
    } else {
        name.to_owned()
    }
}

fn alphabet(body: &str) -> Option<String> {
    let word = body.trim().strip_prefix('\\')?;
    let (name, arg) = word.split_at(word.bytes().take_while(u8::is_ascii_alphabetic).count());
    let arg = arg.trim_start();
    let letter = match group(arg, '{', '}') {
        Some((value, "")) => value,
        _ => arg,
    };
    if letter.len() != 1 || !letter.as_bytes()[0].is_ascii_alphanumeric() {
        return None;
    }
    let family = match name {
        "mathbb" => "bb",
        "mathcal" => "cal",
        "mathfrak" => "frak",
        "mathscr" => "scr",
        "mathbf" => "bold",
        "mathtt" => "mono",
        "mathsf" => "sans",
        "mathit" => "italic",
        "mathnormal" => "normal",
        "mathrm" => "upright",
        _ => return None,
    };
    Some(format!("{family}({letter})"))
}

const FIXED_ABS: &str = r"fixed(| \arg; |)";
const SCALABLE_ABS: &str = r"lr(| \arg; |)";

// A one-argument declaration whose entire body is a native call needs
// no generated function when the author's name already matches that call.
// Other aliases retain the name the author chose.
fn native_wrapper<'a>(name: &str, decl: &Decl<'_>, body: &'a Translation) -> Option<&'a str> {
    if decl.arity != 1
        || decl.operator
        || !body.uses.is_empty()
        || body.needs_single_token
        || !body.ams.is_empty()
    {
        return None;
    }
    if name == "abs" && matches!(body.text.as_str(), FIXED_ABS | SCALABLE_ABS) {
        return Some("abs");
    }
    let head = body.text.strip_suffix(r"(\arg;)")?;
    (name == head && yu_syntax::yumark_math_builtin(head)).then_some(head)
}

pub(in super::super) struct Alias {
    pub declaration: [usize; 2],
    pub spelling: String,
    pub call: bool,
    pub fixed_abs: bool,
    pub scalable_abs: bool,
}

/// Recover aliases independently so deleting a use is detectable even
/// when the draft contains no generated declaration.
pub(in super::super) fn direct_declarations(tex: &str) -> BTreeMap<&str, Alias> {
    let catalog = Catalog::read(tex);
    catalog
        .declarations
        .iter()
        .filter_map(|(&key, d)| {
            let d = d.as_ref().ok()?;
            if d.arity > 1 || d.operator || (d.arity == 0 && alphabet(d.body).is_none()) {
                return None;
            }
            let body = formula::translate(d.body, d.arity == 1, &mut |name| {
                if catalog.declared(name) {
                    Err(String::new())
                } else {
                    Ok(None)
                }
            })
            .ok()?;
            let spelling = if d.arity == 0 {
                let atom = alphabet(d.body)?;
                (body.text == atom).then_some(atom)?
            } else {
                native_wrapper(key, d, &body)?.to_owned()
            };
            Some((
                key,
                Alias {
                    declaration: [d.start, d.end],
                    spelling,
                    call: d.arity == 1,
                    fixed_abs: d.arity == 1 && body.text == FIXED_ABS,
                    scalable_abs: d.arity == 1 && body.text == SCALABLE_ABS,
                },
            ))
        })
        .collect()
}

pub(in super::super) fn inner_decl(tex: &str, name: &str) -> bool {
    matches!(declaration(tex, tex.len()), Some((key, Ok(d), "")) if key == name && d.arity == 2 && Catalog::default().inner(d.body))
}
