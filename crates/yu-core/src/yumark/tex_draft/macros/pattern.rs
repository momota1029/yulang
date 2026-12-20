//! Recognize a closed set of command bodies by their tokens. A match must
//! account for the entire body, including nested groups. Never run TeX.
use super::{Catalog, group};

#[derive(Clone, Copy)]
struct Tokens<'a>(&'a str);

impl<'a> Tokens<'a> {
    // Comments at token boundaries are common in multiline wrappers.
    // Do not splice control words or text across them.
    fn rest(self) -> &'a str {
        let mut s = self.0.trim_start();
        while let Some(comment) = s.strip_prefix('%') {
            let Some((_, next)) = comment.split_once('\n') else {
                break;
            };
            s = next.trim_start();
        }
        s
    }
    fn word(&mut self) -> Option<&'a str> {
        let s = self.rest().strip_prefix('\\')?;
        let n = s.bytes().take_while(u8::is_ascii_alphabetic).count();
        if n == 0 {
            return None;
        }
        self.0 = &s[n..];
        Some(&s[..n])
    }

    fn take(&mut self, word: &str) -> bool {
        let mut copy = *self;
        if copy.word() != Some(word) {
            return false;
        }
        *self = copy;
        true
    }

    fn arg(&mut self) -> Option<&'a str> {
        let (s, rest) = group(self.rest(), '{', '}')?;
        self.0 = rest;
        Some(s)
    }

    fn done(self) -> Option<()> {
        self.rest().is_empty().then_some(())
    }

    fn only_arg(mut self) -> Option<Self> {
        let child = self.arg()?;
        self.done()?;
        Some(Self(child))
    }
}

impl Catalog<'_> {
    // \hyperref[#1]{\textsf{(\ref*{#1})}} is an equation reference.
    // A fixed link, additional text, or different target is not an alias.
    pub(in super::super) fn reference(&self, name: &str) -> bool {
        if !self.declarations.contains_key(name) {
            return matches!(name, "ref" | "eqref" | "Cref" | "cref" | "autoref");
        }
        self.reference_wrapper(name).is_some()
    }

    fn reference_wrapper(&self, name: &str) -> Option<()> {
        let decl = self.declarations.get(name)?.as_ref().ok()?;
        if decl.arity != 1 || decl.operator {
            return None;
        }
        let mut body = Tokens(decl.body);
        if body.take("hyperref") {
            let (target, rest) = group(body.0, '[', ']')?;
            if target != "#1" || self.declarations.contains_key("hyperref") {
                return None;
            }
            body = Tokens(rest).only_arg()?;
        }
        for _ in 0..8 {
            let mut wrapper = body;
            if let Some(font @ ("textsf" | "textbf" | "textit" | "textrm")) = wrapper.word() {
                if self.declarations.contains_key(font) {
                    return None;
                }
                body = wrapper.only_arg()?;
            } else if let Some(s) = body.0.trim().strip_prefix('(') {
                body = Tokens(s.strip_suffix(')')?);
            } else {
                break;
            }
        }
        let cmd = body.word()?;
        if !matches!(cmd, "ref" | "eqref" | "Cref" | "cref" | "autoref")
            || self.declarations.contains_key(cmd)
        {
            return None;
        }
        body.0 = body.0.strip_prefix('*').unwrap_or(body.0);
        (body.only_arg()?.0 == "#1").then_some(())
    }
}

fn inner_body(s: &str) -> bool {
    let mut body = Tokens(s);
    if !body.take("langle") {
        return false;
    }
    for token in ["#1", ",", "#2"] {
        let Some(tail) = body.rest().strip_prefix(token) else {
            return false;
        };
        body = Tokens(tail);
    }
    body.take("rangle") && body.done().is_some()
}

impl Catalog<'_> {
    pub(super) fn inner(&self, body: &str) -> bool {
        !self.declarations.contains_key("langle")
            && !self.declarations.contains_key("rangle")
            && inner_body(body)
    }
}

type Color = [u8; 3];

fn color(model: &str, value: &str) -> Option<Color> {
    match model {
        "HTML" if value.len() == 6 && value.bytes().all(|b| b.is_ascii_hexdigit()) => {
            let hex = |i| u8::from_str_radix(&value[i..i + 2], 16).ok();
            Some([hex(0)?, hex(2)?, hex(4)?])
        }
        "RGB" => {
            let mut parts = value.split(',');
            let mut channel = || parts.next()?.trim().parse().ok();
            let rgb = [channel()?, channel()?, channel()?];
            parts.next().is_none().then_some(rgb)
        }
        _ => None,
    }
}

// Parse decimal point lengths exactly. Other units depend on the active
// font or register values and must stay in the source.
fn points(value: &str) -> Option<u32> {
    let s = value.trim().strip_suffix("pt")?;
    let (whole, frac) = s.split_once('.').unwrap_or((s, ""));
    if whole.is_empty() && frac.is_empty()
        || frac.len() > 3
        || !frac.bytes().all(|b| b.is_ascii_digit())
    {
        return None;
    }
    let pt: u32 = if whole.is_empty() {
        0
    } else {
        whole.parse().ok()?
    };
    let sub: u32 = format!("{frac:0<3}").parse().ok()?;
    pt.checked_mul(1000)?.checked_add(sub)
}

fn rgb([r, g, b]: Color) -> String {
    format!("rgb {{red:{r}, green:{g}, blue:{b}}}")
}

impl<'a> Catalog<'a> {
    pub(super) fn read_color(&mut self, line: &'a str, global: bool) -> Option<&'a str> {
        let mut body = Tokens(line);
        if !body.take("definecolor") {
            return None;
        }
        let name = body.arg()?;
        let model = body.arg()?;
        let value = body.arg()?;
        let rgb = if global { color(model, value) } else { None };
        self.colors
            .entry(name)
            .and_modify(|c| *c = None)
            .or_insert(rgb);
        Some(body.0)
    }

    // Compile a presentation-only wrapper. None of the steps may consume
    // a second expression, reorder arguments, or hide an unknown command.
    pub(super) fn highlight(&self, raw: &str) -> Option<String> {
        let mut body = Tokens(raw);
        let mathord = body.take("mathord");
        if mathord {
            body = body.only_arg()?;
        }
        let scoped = body.take("begingroup");
        if (!mathord && !scoped) || !body.take("setlength") || body.arg()? != r"\fboxsep" {
            return None;
        }
        let pad = points(body.arg()?)?;
        if !body.take("colorbox") {
            return None;
        }
        let fill = rgb((*self.colors.get(body.arg()?)?)?);
        let mut inside = Tokens(body.arg()?);
        if scoped && !body.take("endgroup") {
            return None;
        }
        body.done()?;
        if !inside.take("color") {
            return None;
        }
        let ink = rgb((*self.colors.get(inside.arg()?)?)?);
        let mut formula = Tokens(
            inside
                .rest()
                .trim_end()
                .strip_prefix('$')?
                .strip_suffix('$')?,
        );
        let display = formula.take("displaystyle");
        let heavy = formula.take("bm") || formula.take("boldsymbol");
        if heavy {
            formula = formula.only_arg()?;
        }
        if formula.0.trim() != "#1"
            || [
                "mathord",
                "begingroup",
                "endgroup",
                "setlength",
                "fboxsep",
                "colorbox",
                "color",
                "definecolor",
                "bm",
                "boldsymbol",
                "displaystyle",
            ]
            .iter()
            .any(|k| self.declared(k))
        {
            return None;
        }
        Some(format!(
            "highlight {{ink:{ink}, fill:{fill}, pad:{pad}, heavy:{heavy}, display:{display}}} arg"
        ))
    }
}
