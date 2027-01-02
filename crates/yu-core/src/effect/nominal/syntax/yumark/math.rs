//! A formula is a sequence of constant fragments and typed Yulang holes.
//! Keep holes in lexical order, including when MathML needs subscripts first.
use super::super::{Cause, Diagnostic, K, Node, SyntaxToken, error, one, unsupported};
use rowan::NodeOrToken::{self, Node as N, Token as T};
use yu_syntax::{yumark_array, yumark_math_symbol};

const RIGHT_CELL: &str = "<mtd style='text-align:left;padding-inline:0'>";

fn variant_limit(name: &str) -> bool {
    matches!(name, "varprojlim" | "varinjlim" | "varlimsup" | "varliminf")
}

// Only these relations are automatic alignment points in multiline displays.
fn relation(s: &str) -> Option<&str> {
    Some(match s {
        "in" => "∈",
        "->" => "→",
        "=>" => "⇒",
        "!=" => "≠",
        ">=" => "≥",
        "<=" => "≤",
        ":=" | "≔" => "≔",
        "=:" | "≕" => "≕",
        "=" | "<" | ">" | "∈" | "→" | "⇒" | "≠" | "≥" | "≤" => s,
        _ => return None,
    })
}

// Like amsmath's \mdots@, look at the following operator, not the
// preceding one. Preserve the automatic spelling even when its current
// glyph is identical to an explicit \ldots or \cdots.
fn centered_dots(next: &str) -> bool {
    match next {
        _ if yu_syntax::yumark_negated_arrow(next).is_some() => return true,
        "bot" => return false, // \bot and \perp share a glyph.
        "mid" | "sum" | "product" | "integral" | "mapsto" => return true,
        _ => {}
    }
    let next = relation(next).unwrap_or(next);
    let symbol = yumark_math_symbol(next).or_else(|| {
        let mut chars = next.chars();
        let c = chars.next()?;
        chars.next().is_none().then_some(c)
    });
    // These are the tokens for which amsmath selects \dotsb@ or
    // \dotsi with the spellings used by the TeX writer. Macro lookahead
    // differs from relation spacing (e.g. \notin and \coloneqq).
    const CENTER: &str = concat!(
        "+-*−×⋅±∗⊠⊞⊟⊡∓÷∘∪∩∧∨⊗⊕⊖⊘⊙⊎⊓⊔⋆⋄⋉⋊∖≀•◁▷⊲⊳†‡⊛⨿",
        "=<>:≤≥∈∣⊥∥≈∼≡≃≍∝≺≻≼≽⪯⪰≪≫⩽⩾≲≳≐⊄⊅≢∋⊂⊃⊆⊇⊊⊋⊈⊉⊑⊒⊣⊢⊩⊬",
        "⋐⋑≰≱≇≁≄≉≮≯⋠⋡⊀⊁≶≷≒⊵⊴∤∦∵∴◀▶",
        "→⇒←↔⇔⇐⟶⟵⟷⟺⟹⟸↪↩↠↞⇀⇁↼↽⇌⇆⇄⇇⇉↦⟼⇝↛⇍⇏⇎↗↘↖↙↾↿⇂⇃",
        "∑∏∐⋃⋂⨁⨂⨀⋁⋀⨄⨆⨌∭∮∫∬",
    );
    symbol.is_some_and(|c| CENTER.contains(c))
}

type Item = NodeOrToken<Node, SyntaxToken>;
type Check<T> = Result<T, Diagnostic>;
pub(in super::super) enum Part {
    Text(String),
    Embed(Node),
}

#[derive(Default)]
struct Output {
    parts: Vec<Part>,
    sans: bool,
}

impl Output {
    fn push(&mut self, s: &str) {
        if let Some(Part::Text(t)) = self.parts.last_mut() {
            t.push_str(s);
        } else {
            self.parts.push(Part::Text(s.into()));
        }
    }
    fn token(&mut self, tag: &str, text: &str) {
        self.push("<");
        self.push(tag);
        self.push(">");
        self.escaped(text);
        self.push("</");
        self.push(tag);
        self.push(">");
    }
    fn escaped(&mut self, text: &str) {
        for c in text.chars() {
            match c {
                '&' => self.push("&amp;"),
                '<' => self.push("&lt;"),
                '>' => self.push("&gt;"),
                _ => self.push(c.encode_utf8(&mut [0; 4])),
            }
        }
    }
}

// Reserve every run emitted as mtext when preparing the font metrics,
// including atoms with a keyboard spelling instead of a quoted string.
pub(in super::super) fn text_atom(name: &str) -> Option<&str> {
    match name {
        "diamond.stroked" => Some("◇"),
        "root" => Some(""),
        s => s.strip_prefix('"')?.strip_suffix('"'),
    }
}

fn bold_greek(name: &str) -> Option<char> {
    let c = yumark_math_symbol(name).or_else(|| {
        let mut chars = name.chars();
        let c = chars.next()?;
        chars.next().is_none().then_some(c)
    })?;
    let (first, base) = match c {
        'Α'..='Ω' if c != '\u{3a2}' => ('Α', '𝜜'),
        'α'..='ω' => ('α', '𝜶'),
        _ => return "𝝐𝝑𝝒𝝓𝝔𝝕".chars().nth("ϵϑϰϕϱϖ".chars().position(|v| v == c)?),
    };
    char::from_u32(base as u32 + (c as u32 - first as u32))
}

fn symbol(x: &Item) -> &str {
    match x {
        T(t) => t.text(),
        N(_) => "",
    }
}

fn items(n: &Node) -> Vec<Item> {
    n.children_with_tokens()
        .filter(|t| {
            !matches!(
                t.kind(),
                K::Whitespace
                    | K::LineComment
                    | K::BlockComment
                    | K::LParen
                    | K::RParen
                    | K::LBracket
                    | K::RBracket
            )
        })
        .collect()
}

// Delimiters belong to the group, not its first or last argument. Only
// round parentheses may be elided around a script or a fraction operand.
fn delimiters(g: &Node) -> Option<(&'static str, &'static str)> {
    if g.kind() != K::MathGroup {
        return None;
    }
    let left = match g.first_token()?.kind() {
        K::LParen => "(",
        K::LBracket => "[",
        _ => return None,
    };
    let right = match g.last_token()?.kind() {
        K::RParen => ")",
        K::RBracket => "]",
        _ => return None,
    };
    Some((left, right))
}

fn arguments(g: &Node) -> bool {
    delimiters(g) == Some(("(", ")"))
}

fn row_gap(part: &[Item]) -> Check<Option<yumark_array::Gap>> {
    let [T(t), N(g)] = part else {
        return Ok(None);
    };
    if t.text() != "rowgap" || !arguments(g) {
        return Ok(None);
    }
    let text = dimension(g)?;
    yumark_array::Gap::parse(&text, false)
        .filter(|gap| gap.value != 0)
        .map(Some)
        .ok_or_else(|| unsupported(g))
}

fn dimension(g: &Node) -> Check<String> {
    let args = items(g);
    if args.iter().any(|item| symbol(item).is_empty()) {
        return Err(unsupported(g));
    }
    Ok(args.iter().map(symbol).collect())
}

pub(in super::super) fn plan(n: &Node) -> Check<Vec<Part>> {
    // The projected manuscript gives a declared group its own site.
    // Quoted and nested formulas retain the literal identifier token.
    let mut children = n.children().peekable();
    let declared = children.next_if(|c| c.kind() == K::IdentifierExpression);
    let body = children
        .next()
        .filter(|c| c.kind() == K::MathBody)
        .ok_or_else(|| unsupported(n))?;
    if children.next().is_some() {
        return Err(unsupported(n));
    }
    let mut out = Output::default();
    let xs = items(&body);
    let branches = n.children_with_tokens().any(|t| t.kind() == K::ColonColon);
    let split = n.children_with_tokens().any(|t| t.kind() == K::Colon);
    // A gather uses ordinary display numbering, with one unaligned
    // cell per row. Nested groups and embedded calls own their commas.
    let gather = matches!(xs.as_slice(), [T(t), N(g)] if t.text() == "gather" && arguments(g));
    if split
        || branches
        || (n.kind() == K::BlockMathExpression
            && (gather || xs.iter().any(|x| matches!(symbol(x), "&" | "\\"))))
    {
        let name = declared.and_then(|id| id.first_token()).or_else(|| {
            n.children_with_tokens().find_map(|x| match x {
                T(t) if t.kind() == K::Identifier => Some(t),
                _ => None,
            })
        });
        let key = (split || branches).then(|| name.as_ref().map_or("", |t| t.text()));
        if let [T(t), N(g)] = xs.as_slice()
            && matches!(t.text(), "multline" | "gather")
            && arguments(g)
        {
            let inner = items(g);
            if inner.iter().any(|x| matches!(symbol(x), "&" | "\\"))
                || inner.split(|x| symbol(x) == ",").any(<[_]>::is_empty)
            {
                return Err(error(g, Cause::Arity));
            }
            if gather {
                out.alignment(g, &inner, ",", key.map(|k| (k, branches)))?;
                return Ok(out.parts);
            }
            if branches {
                return Err(unsupported(g));
            }
            let key = key.ok_or_else(|| unsupported(g))?;
            if !inner.iter().any(|x| symbol(x) == ",") {
                return Err(error(g, Cause::Arity));
            }
            out.push("<mtable data-multline='");
            out.push(key);
            out.push("' columnspacing='0em' columnalign='right left'>");
            for line in inner.split(|x| symbol(x) == ",") {
                out.push("<mtr><mtd style='text-align:right;padding-inline:0'>");
                out.row(g, line)?;
                out.push("</mtd></mtr>");
            }
            out.push("</mtable>");
        } else {
            out.alignment(&body, &xs, "\\", key.map(|k| (k, branches)))?;
        }
    } else if n.kind() == K::BlockMathExpression {
        out.display_cell(&body, &xs)?;
    } else {
        out.row(&body, &xs)?;
    }
    Ok(out.parts)
}

impl Output {
    fn alignment(
        &mut self,
        n: &Node,
        xs: &[Item],
        row: &str,
        split: Option<(&str, bool)>,
    ) -> Check<()> {
        self.push("<mtable");
        if let Some((key, branches)) = split {
            // The parser restricts this attribute to an identifier or empty text.
            self.push(if branches {
                " data-branches='"
            } else {
                " data-split='"
            });
            self.push(key);
            self.push("'");
        }
        self.push(" columnspacing='0em' columnalign='right left'>");
        self.table_rows(n, xs, row, "&", matches!(split, Some((_, false))))
    }

    fn matrix(&mut self, n: &Node, xs: &[Item], small: bool) -> Check<()> {
        self.push(if small {
            "<mtable data-smallmatrix='true'>"
        } else {
            "<mtable>"
        });
        self.table_rows(n, xs, ";", ",", false)
    }

    fn table_rows(
        &mut self,
        n: &Node,
        xs: &[Item],
        row: &str,
        col: &str,
        split: bool,
    ) -> Check<()> {
        let multiline = row == "\\" && xs.iter().any(|x| symbol(x) == row);
        for line in xs.split(|x| symbol(x) == row) {
            let auto = multiline && !line.iter().any(|x| symbol(x) == col);
            self.push("<mtr>");
            for (i, cell) in line.split(|x| symbol(x) == col).enumerate() {
                // Chromium ignores MathML's legacy columnalign. Assign the
                // two edges explicitly, without changing matrix cells.
                self.push(match (col, i % 2) {
                    ("&", _) if row == "," => "<mtd style='text-align:center;padding-inline:0'>",
                    ("&", 0) => "<mtd style='text-align:right;padding-inline:0'>",
                    ("&", _) => RIGHT_CELL,
                    _ => "<mtd>",
                });
                if n.kind() == K::MathBody && cell.len() == xs.len() && split {
                    self.display_cell(n, cell)?;
                } else {
                    self.row_with_alignment(n, cell, auto)?;
                }
                self.push("</mtd>");
            }
            self.push("</mtr>");
        }
        self.push("</mtable>");
        Ok(())
    }

    // Only column letters and separators, followed by integer lengths
    // and flags, reach the MathML attribute. Keep holes in reading order.
    fn array(&mut self, n: &Node, xs: &[Item]) -> Check<()> {
        let mut parts = xs.split(|x| symbol(x) == ";");
        let Some([T(head)]) = parts.next() else {
            return Err(unsupported(n));
        };
        let spec = head
            .text()
            .strip_prefix('"')
            .and_then(|s| s.strip_suffix('"'))
            .ok_or_else(|| unsupported(n))?;
        let cols = yumark_array::columns(spec).ok_or_else(|| unsupported(n))?;
        let mut rows = Vec::new();
        let mut settings = spec.to_string();
        let mut gap = yumark_array::Gap::default();
        let mut line = false;
        for part in parts {
            if let [T(t)] = part
                && t.text() == "hline"
            {
                if line {
                    return Err(unsupported(n));
                }
                line = true;
                continue;
            }
            if let Some(extra) = row_gap(part)? {
                if rows.is_empty() || gap.value != 0 {
                    return Err(unsupported(n));
                }
                gap = extra;
                continue;
            }
            if part.iter().all(|x| symbol(x) == "&") {
                return Err(error(n, Cause::Arity));
            }
            settings.push_str(&format!(" {} {} {}", gap.value, gap.unit, u8::from(line)));
            rows.push(part);
            gap = yumark_array::Gap::default();
            line = false;
        }
        if rows.is_empty() {
            return Err(error(n, Cause::Arity));
        }
        settings.push_str(&format!(" {} {} {}", gap.value, gap.unit, u8::from(line)));
        self.push("<mrow><mtable data-array='");
        self.push(&settings);
        self.push("'>");
        for cells in rows {
            self.push("<mtr>");
            let mut width = 0;
            for cell in cells.split(|x| symbol(x) == "&") {
                if let [T(t), N(g)] = cell
                    && t.text() == "colspan"
                    && arguments(g)
                {
                    let args = items(g);
                    let [T(count), sep, body @ ..] = args.as_slice() else {
                        return Err(unsupported(g));
                    };
                    let size = yumark_array::span(count.text())
                        .filter(|_| symbol(sep) == ";" && !body.is_empty())
                        .ok_or_else(|| unsupported(g))?;
                    self.push(&format!("<mtd columnspan='{size}'>"));
                    self.row(n, body)?;
                    width += size;
                } else {
                    self.push("<mtd>");
                    if !cell.is_empty() {
                        self.row(n, cell)?;
                    }
                    width += 1;
                }
                self.push("</mtd>");
            }
            if width != cols {
                return Err(error(n, Cause::Arity));
            }
            self.push("</mtr>");
        }
        self.push("</mtable></mrow>");
        Ok(())
    }

    fn grouped_rows(&mut self, n: &Node, xs: &[Item], op: &str) -> Check<()> {
        let cases = op == "cases";
        let right = op == "rcases";
        let split = op == "split";
        let paired = right || op == "aligned" || split;
        let xs = match xs {
            [rest @ .., t] if cases && symbol(t) == "," => rest,
            _ => xs,
        };
        let two = split || xs.iter().any(|x| symbol(x) == "&");
        if (two && !cases && !paired) || (!two && op == "aligned") {
            return Err(error(n, Cause::Arity));
        }
        self.push("<mrow>");
        if cases {
            self.push("<mo>{</mo>");
        }
        self.push(match op {
            "split" => "<mtable columnalign='right left' data-ams-split='true'>",
            "aligned" | "rcases" if two => "<mtable columnalign='right left'>",
            "gathered" => "<mtable columnalign='center'>",
            "substack" => "<mtable columnalign='center' scriptlevel='1'>",
            "subarray" => "<mtable columnalign='left' scriptlevel='1'>",
            _ => "<mtable columnalign='left'>",
        });
        let separator = if cases { "," } else { ";" };
        // Keep row gaps on the preceding row, never as a phantom cell.
        // A nested expression has its own separators and row settings.
        let gaps = matches!(op, "cases" | "aligned" | "split" | "gathered");
        let mut lines = xs.split(|x| symbol(x) == separator).peekable();
        while let Some(line) = lines.next() {
            if gaps && row_gap(line)?.is_some() {
                return Err(unsupported(n));
            }
            let mut cells = line.split(|x| symbol(x) == "&");
            let value = cells.next().unwrap();
            let test = cells.next();
            // A continuation in an AMS aligned block may start at
            // the alignment tab. Its right-hand cell is still required.
            if (value.is_empty() && (test.is_none() || !(split || op == "aligned")))
                || test.is_some_and(<[_]>::is_empty)
                || paired && two && !split && test.is_none()
                || cells.next().is_some()
            {
                return Err(error(n, Cause::Arity));
            }
            if gaps
                && let Some(next) = lines.peek()
                && let Some(gap) = row_gap(next)?
            {
                lines.next();
                if lines.peek().is_none() {
                    return Err(unsupported(n));
                }
                self.push(&format!(
                    "<mtr data-rowgap='{} {}'><mtd>",
                    gap.value, gap.unit
                ));
            } else {
                self.push("<mtr><mtd>");
            }
            if !value.is_empty() {
                self.row(n, value)?;
            }
            if two {
                self.push("</mtd><mtd>");
                if let Some(test) = test {
                    self.row(n, test)?;
                }
            }
            self.push("</mtd></mtr>");
        }
        if right {
            self.push("</mtable><mo>}</mo></mrow>");
        } else {
            self.push("</mtable></mrow>");
        }
        Ok(())
    }

    // fixed((...)) is one atom, even when it contains fractions, calls
    // or typed holes. Only its own two marks are fixed.
    // The math parser has already grouped parentheses, quoted strings and
    // embedded calls. Only a top-level semicolon separates premises.
    fn premises(&mut self, g: &Node, xs: &[Item]) -> Check<()> {
        self.push("<mtable class='premises'><mtr>");
        for part in xs.split(|x| symbol(x) == ";") {
            if part.is_empty() {
                return Err(error(g, Cause::Arity));
            }
            self.push("<mtd>");
            self.row(g, part)?;
            self.push("</mtd>");
        }
        self.push("</mtr></mtable>");
        Ok(())
    }

    fn inference(&mut self, g: &Node, xs: &[Item]) -> Check<()> {
        let mut args = xs.split(|x| symbol(x) == ",");
        let (Some(top), Some(bottom)) = (args.next(), args.next()) else {
            return Err(error(g, Cause::Arity));
        };
        let label = match args.next() {
            Some([T(t)])
                if t.text().starts_with('"') && t.text().ends_with('"') && t.text().len() >= 2 =>
            {
                Some(&t.text()[1..t.text().len() - 1])
            }
            None => None,
            _ => return Err(unsupported(g)),
        };
        if args.next().is_some() || top.is_empty() || bottom.is_empty() {
            return Err(error(g, Cause::Arity));
        }
        self.push("<mrow class='infer'>");
        if matches!(top, [T(t)] if t.text() == "\"\"") {
            // mathpartir omits the fraction bar on an axiom.
            self.row(g, bottom)?;
        } else {
            self.push("<mfrac>");
            self.row(g, top)?;
            self.row(g, bottom)?;
            self.push("</mfrac>");
        }
        if let Some(name) = label.filter(|name| !name.is_empty()) {
            self.token("mtext", name);
        }
        self.push("</mrow>");
        Ok(())
    }

    // Explicit pairs retain TeX's Inner spacing and bind scripts to the
    // whole pair even at natural height. Bare lr(x+y) just groups.
    fn explicit_pair(&mut self, n: &Node, xs: &[Item], fixed: bool) -> Check<bool> {
        let group;
        let grouped = match xs {
            [N(g)] if delimiters(g).is_some() => {
                group = items(g);
                Some((g, group.as_slice()))
            }
            _ => None,
        };
        if !fixed
            && !grouped.is_some_and(|(g, body)| {
                !body.is_empty() && matches!(delimiters(g), Some(("(", ")") | ("[", "]")))
            })
            && !matches!(xs, [a, _, .., b]
                if matches!((symbol(a), symbol(b)), ("|", "|") | ("brace.l", "brace.r")))
            && !grouped
                .map_or(xs, |(_, part)| part)
                .iter()
                .any(|x| symbol(x) == "middle")
        {
            return Ok(false);
        }
        let (l, r, mut body) = match (grouped, xs) {
            (Some((g, inner)), _) => {
                let (l, r) = delimiters(g).ok_or_else(|| unsupported(g))?;
                (l, r, inner)
            }
            (_, [a, body @ .., b]) => {
                let (l, r) = match (symbol(a), symbol(b)) {
                    ("brace.l", "brace.r") => ("{", "}"),
                    ("angle.l" | "⟨", "angle.r" | "⟩") => ("⟨", "⟩"),
                    ("floor.l" | "⌊", "floor.r" | "⌋") => ("⌊", "⌋"),
                    ("ceil.l" | "⌈", "ceil.r" | "⌉") => ("⌈", "⌉"),
                    ("|", "|") => ("|", "|"),
                    ("||" | "‖", "||" | "‖") => ("‖", "‖"),
                    _ => return Err(unsupported(n)),
                };
                (l, r, body)
            }
            _ => return Err(unsupported(n)),
        };
        if body.is_empty() {
            return Err(error(n, Cause::Arity));
        }
        let fence = if fixed {
            "<mo stretchy='false'>"
        } else {
            "<mo fence='true' stretchy='true'>"
        };
        self.push("<mrow>");
        self.push(fence);
        self.push(l);
        self.push("</mo>");
        // Each fragment is its own math list, so e.g. the plus in
        // \middle|+y is unary. All the bars share one stretching axis.
        while let Some(at) = body.iter().position(|x| symbol(x) == "middle") {
            let [_, N(arg), rest @ ..] = &body[at..] else {
                return Err(unsupported(n));
            };
            if fixed
                || at == 0
                || rest.is_empty()
                || !arguments(arg)
                || !matches!(items(arg).as_slice(), [item] if symbol(item) == "bar")
            {
                return Err(unsupported(arg));
            }
            self.row(n, &body[..at])?;
            self.push("<mo separator='true' stretchy='true' lspace='0em' rspace='0em'>|</mo>");
            body = rest;
        }
        self.row(n, body)?;
        self.push(fence);
        self.push(r);
        self.push("</mo></mrow>");
        Ok(true)
    }

    fn row(&mut self, n: &Node, xs: &[Item]) -> Check<()> {
        self.row_with_alignment(n, xs, false)
    }

    fn row_with_alignment(&mut self, n: &Node, xs: &[Item], auto: bool) -> Check<()> {
        self.math_row(n, xs, auto, false)
    }

    fn math_row(&mut self, n: &Node, xs: &[Item], auto: bool, paired: bool) -> Check<()> {
        self.push("<mrow>");
        self.row_body(n, xs, auto, paired)?;
        self.push("</mrow>");
        Ok(())
    }

    fn display_cell(&mut self, n: &Node, xs: &[Item]) -> Check<()> {
        // Unlike aligned, split owns the equation body. A trailing
        // label, tag or numbering directive still belongs to the outer
        // display. Keep the existing $$: grouping and row syntax intact.
        if let [T(t), N(g), rest @ ..] = xs
            && t.text() == "split"
            && arguments(g)
        {
            if rest.iter().any(|x| x.kind() != K::YmInlineRef) {
                return Err(unsupported(g));
            }
            self.push("<mrow>");
            self.grouped_rows(g, &items(g), "split")?;
            self.row_body(n, rest, false, false)?;
            self.push("</mrow>");
            return Ok(());
        }
        self.row(n, xs)
    }

    fn row_body(&mut self, n: &Node, mut xs: &[Item], mut auto: bool, paired: bool) -> Check<()> {
        let items = xs;
        while !xs.is_empty() {
            let offset = items.len() - xs.len();
            let mut left = Factor::read(n, &mut xs)?;
            if matches!(left.base, Primary::Symbol("dots"))
                && left.first.is_none()
                && centered_dots(symbol_at(xs))
            {
                self.push("<mo class='dots'>⋯</mo>");
                continue;
            }
            // In || dot ||_p both literal bars are ordinary operands.
            // Keep the closing one as the nucleus of its own script.
            // In lr(|| dot ||) the author explicitly asked for fences.
            if !paired
                && let Primary::Symbol(mark @ ("|" | "||" | "‖")) = left.base
                && placeholder_bar(items, offset, mark)
            {
                left.base = Primary::OrdinaryBar(if mark == "|" { "|" } else { "‖" });
            }
            if symbol_at(xs) == "/" {
                xs = &xs[1..];
                let right = Factor::read(n, &mut xs)?;
                self.push("<mfrac>");
                self.factor(n, left, true)?;
                self.factor(n, right, true)?;
                self.push("</mfrac>");
            } else {
                // The factor reader already owns groups, scripts and holes.
                // Split only the outer row, without revisiting any embedding.
                if auto
                    && (matches!(left.base, Primary::Symbol(s) if relation(s).is_some())
                        || matches!(
                            left.base,
                            Primary::Group("xrightarrow" | "xleftarrow" | "xmapsto", _)
                        ))
                {
                    self.push("</mrow></mtd>");
                    self.push(RIGHT_CELL);
                    self.push("<mrow>");
                    auto = false;
                }
                self.factor(n, left, false)?;
            }
        }
        Ok(())
    }

    fn factor(&mut self, n: &Node, f: Factor<'_>, strip: bool) -> Check<()> {
        // Keep superscript-first syntax in its original evaluation order
        // by nesting the two script operators in that case.

        let limits = matches!(f.base, Primary::Group("limits", _))
            || matches!(f.base, Primary::Symbol(name) if variant_limit(name));
        let (lower, upper, both, upper_first) = if limits {
            (
                ("<munder>", "</munder>"),
                ("<mover>", "</mover>"),
                ("<munderover>", "</munderover>"),
                "<munder><mover>",
            )
        } else {
            (
                ("<msub>", "</msub>"),
                ("<msup>", "</msup>"),
                ("<msubsup>", "</msubsup>"),
                "<msub><msup>",
            )
        };
        let (open, close) = match (f.first, f.second) {
            (None, None) => ("", ""),
            (Some(("_", _)), None) => lower,
            (Some(("^", _)), None) => upper,
            (Some(("_", _)), Some(("^", _))) => both,
            (Some(("^", _)), Some(("_", _))) => (upper_first, lower.1),
            _ => return Err(unsupported(n)),
        };
        self.push(open);
        self.primary(n, f.base, strip && f.first.is_none())?;
        if let Some((kind, x)) = f.first {
            self.primary(n, x, true)?;
            if kind == "^" && f.second.is_some() {
                self.push(upper.1);
            }
        }
        if let Some((_, x)) = f.second {
            self.primary(n, x, true)?;
        }
        self.push(close);
        Ok(())
    }

    fn annotated(&mut self, n: &Node, op: &str, inner: &[Item]) -> Check<()> {
        let mut args = inner.split(|x| symbol(x) == ",");
        let first = args.next().unwrap();
        let second = args.next();
        if first.is_empty() || second.is_some_and(<[_]>::is_empty) || args.next().is_some() {
            return Err(error(n, Cause::Arity));
        }
        if matches!(op, "xrightarrow" | "xleftarrow" | "xmapsto") {
            // Upper note first, even if both notes contain effectful holes.
            let lower_only = second.is_some() && matches!(first, [T(t)] if t.text() == r#""""#);
            if second.is_some() {
                self.push("<munder accentunder='false'>");
            }
            if !lower_only {
                self.push("<mover accent='false'>");
            }
            self.push("<mo stretchy='true'>");
            self.push(match op {
                "xrightarrow" => "→",
                "xmapsto" => "↦",
                _ => "←",
            });
            self.push("</mo>");
            if !lower_only {
                self.row(n, first)?;
                self.push("</mover>");
            }
            if let Some(lower) = second {
                self.row(n, lower)?;
                self.push("</munder>");
            }
            return Ok(());
        }
        let below = op == "underbrace";
        let close = if below { "</munder>" } else { "</mover>" };
        if second.is_some() {
            self.push(if below {
                "<munder accentunder='false'>"
            } else {
                "<mover accent='false'>"
            });
        }
        self.push(if below {
            "<munder accentunder='true'>"
        } else {
            "<mover accent='true'>"
        });
        self.row(n, first)?;
        self.push(if below {
            "<mo class='brace' stretchy='true'>⏟</mo>"
        } else {
            "<mo class='brace' stretchy='true'>⏞</mo>"
        });
        self.push(close);
        if let Some(arg) = second {
            let [key, eq, rest @ ..] = arg else {
                return Err(error(n, Cause::Arity));
            };
            if symbol(key) != "text" || symbol(eq) != "=" || rest.is_empty() {
                return Err(error(n, Cause::Arity));
            }
            self.row(n, rest)?;
            self.push(close);
        }
        Ok(())
    }

    fn letters(&mut self, g: &Node, op: &str, letters: &str) -> Check<()> {
        if letters.len() > 1 {
            self.push("<mrow>");
        }
        for byte in letters.bytes() {
            if op == "scr" && byte.is_ascii_uppercase() {
                self.push("<mi mathvariant='script'>");
                self.push(char::from(byte).encode_utf8(&mut [0; 4]));
                self.push("</mi>");
            } else {
                let glyph =
                    crate::typeset::alphabet::styled(op, byte).ok_or_else(|| unsupported(g))?;
                if op == "normal" {
                    // Keep an explicit reset distinct from a plain variable,
                    // even when a macro later embeds this value inside sans.
                    self.push("<mi class='normal'>");
                    self.push(glyph.encode_utf8(&mut [0; 4]));
                    self.push("</mi>");
                } else {
                    self.token("mi", glyph.encode_utf8(&mut [0; 4]));
                }
            }
        }
        if letters.len() > 1 {
            self.push("</mrow>");
        }
        Ok(())
    }

    fn primary(&mut self, n: &Node, x: Primary<'_>, strip: bool) -> Check<()> {
        match x {
            Primary::Embed(e) => self.parts.push(Part::Embed(one(e, K::OperatorChain)?)),
            Primary::Symbol(s) => self.atom(n, s)?,
            Primary::OrdinaryBar(s) => {
                self.push("<mo fence='false'>");
                self.push(s);
                self.push("</mo>");
            }
            Primary::Group(op, g) => {
                let inner = items(g);
                match op {
                    // Keep the literal word convention, even for names like
                    // "in". A compound argument has ordinary math syntax.
                    // Only unstyled atoms inherit the face, so cal(P), text
                    // and operators retain their own meanings.
                    "sans" if !inner.iter().all(|item| {
                        matches!(item, T(t) if t.text().bytes().all(|c| c.is_ascii_alphanumeric()))
                    }) => {
                        let saved = self.sans;
                        self.sans = true;
                        self.push("<mrow class='sans'>");
                        self.row_body(g, &inner, false, false)?;
                        self.push("</mrow>");
                        self.sans = saved;
                    }
                    "scr" | "frak" | "bold" | "bb" | "cal" | "mono" | "sans" | "italic"
                    | "normal" | "upright" => {
                        // Compose bold and italic on literal letters. Keep
                        // embedded expressions out of alphabet lookups.
                        let nested = if op == "bold" {
                            match inner.as_slice() {
                                [T(t), N(arg)] if t.text() == "italic" && arguments(arg) => {
                                    Some(items(arg))
                                }
                                _ => None,
                            }
                        } else {
                            None
                        };
                        let (op, inner) = if let Some(letters) = nested {
                            ("bold-italic", letters)
                        } else {
                            (op, inner)
                        };
                        let mut letters = String::new();
                        for item in inner {
                            let T(t) = item else {
                                return Err(unsupported(g));
                            };
                            letters.push_str(t.text());
                        }
                        if letters.is_empty() {
                            return Err(error(g, Cause::Arity));
                        }
                        // A math alphabet word is one ordinary nucleus. Keep
                        // its explicit face even for one letter or a name
                        // such as "sin" which would otherwise be an operator.
                        if op == "upright" {
                            if !letters.bytes().all(|c| c.is_ascii_alphanumeric()) {
                                return Err(unsupported(g));
                            }
                            self.push("<mi mathvariant='normal'>");
                            self.push(&letters);
                            self.push("</mi>");
                            return Ok(());
                        }
                        if op == "bold"
                            && let Some(glyph) = bold_greek(&letters)
                        {
                            self.token("mi", glyph.encode_utf8(&mut [0; 4]));
                            return Ok(());
                        }
                        self.letters(g, op, &letters)?;
                    }
                    "op" | "limits" => {
                        let [T(t)] = inner.as_slice() else {
                            return Err(error(g, Cause::Arity));
                        };
                        if op == "limits" && t.text() == "integral" {
                            self.push("<mo form='prefix' movablelimits='true'>∫</mo>");
                            return Ok(());
                        }
                        let text = t
                            .text()
                            .strip_prefix('"')
                            .and_then(|s| s.strip_suffix('"'))
                            .filter(|s| !s.is_empty())
                            .ok_or_else(|| unsupported(g))?;
                        self.push(if op == "limits" {
                            "<mo form='prefix' movablelimits='true'>"
                        } else {
                            "<mo form='prefix' movablelimits='false'>"
                        });
                        self.escaped(text);
                        self.push("</mo>");
                    }
                    "underbrace" | "overbrace" | "xrightarrow" | "xleftarrow" | "xmapsto" => {
                        self.annotated(g, op, &inner)?
                    }
                    "frac" | "root" => {
                        let mut args = inner.split(|x| symbol(x) == ",");
                        let a = args.next().unwrap();
                        let b = args.next().ok_or_else(|| unsupported(g))?;
                        if a.is_empty() || b.is_empty() || args.next().is_some() {
                            return Err(unsupported(g));
                        }
                        if op == "frac" {
                            self.push("<mfrac>");
                            self.row(g, a)?;
                            self.row(g, b)?;
                            self.push("</mfrac>");
                        } else {
                            // Keep the index first, even for a typed expression
                            // with effects. Its base has zero advance.
                            self.push("<mrow><msup><mtext></mtext>");
                            self.row(g, a)?;
                            self.push("</msup><msqrt>");
                            self.row(g, b)?;
                            self.push("</msqrt></mrow>");
                        }
                    }
                    "bin" => {
                        if inner.is_empty() || inner.iter().any(|item| symbol(item) == ",") {
                            return Err(error(g, Cause::Arity));
                        }
                        self.push("<mrow class='bin'>");
                        self.row_body(g, &inner, false, false)?;
                        self.push("</mrow>");
                    }
                    "cancel" | "boxed" => {
                        if inner.is_empty() {
                            return Err(unsupported(g));
                        }
                        self.push(if op == "boxed" {
                            "<menclose notation='box'>"
                        } else {
                            "<menclose notation='updiagonalstrike'>"
                        });
                        self.row(g, &inner)?;
                        self.push("</menclose>");
                    }
                    "sqrt" => {
                        self.push("<msqrt>");
                        self.row(g, &inner)?;
                        self.push("</msqrt>");
                    }
                    "widehat" | "widetilde" | "bar" | "hat" | "tilde" | "arrow" | "overline"
                    | "underline" => {
                        if inner.is_empty() {
                            return Err(unsupported(g));
                        }
                        let below = op == "underline";
                        self.push(if below {
                            "<munder accentunder='true'>"
                        } else {
                            "<mover accent='true'>"
                        });
                        self.row(g, &inner)?;
                        self.push(match op {
                            "widehat" => "<mo class='wide' stretchy='true'>\u{302}</mo>",
                            "widetilde" => "<mo class='wide' stretchy='true'>\u{303}</mo>",
                            "bar" => "<mo stretchy='false'>\u{304}</mo>",
                            "hat" => "<mo stretchy='false'>\u{302}</mo>",
                            "tilde" => "<mo stretchy='false'>\u{303}</mo>",
                            "arrow" => "<mo stretchy='false'>\u{20d7}</mo>",
                            "overline" => "<mo stretchy='true'>‾</mo>",
                            _ => "<mo stretchy='true'>_</mo>",
                        });
                        self.push(if below { "</munder>" } else { "</mover>" });
                    }
                    "cases" | "rcases" | "aligned" | "stack" | "gathered" | "substack"
                    | "subarray" => self.grouped_rows(g, &inner, op)?,
                    "hspace" => {
                        let gap = yumark_array::Gap::parse_horizontal(&dimension(g)?)
                            .ok_or_else(|| unsupported(g))?;
                        self.push(&format!(
                            "<mspace data-hspace='{} {}' width='{}'/>",
                            gap.value, gap.unit, gap.length(true)
                        ));
                    }
                    "matrix" | "smallmatrix" => self.matrix(g, &inner, op == "smallmatrix")?,
                    "psmallmatrix" | "bsmallmatrix" | "Bsmallmatrix" | "vsmallmatrix" | "Vsmallmatrix" => {
                        // mathtools gives the scalable pair open/close spacing
                        // on the outside, including under a following script.
                        let (left, right) = match op {
                            "psmallmatrix" => ("(", ")"),
                            "bsmallmatrix" => ("[", "]"),
                            "Bsmallmatrix" => ("{", "}"),
                            "vsmallmatrix" => ("|", "|"),
                            _ => ("‖", "‖"),
                        };
                        self.push("<mrow class='paired'><mrow><mo fence='true' stretchy='true'>");
                        self.push(left);
                        self.push("</mo>");
                        self.matrix(g, &inner, true)?;
                        self.push("<mo fence='true' stretchy='true'>");
                        self.push(right);
                        self.push("</mo></mrow></mrow>");
                    }
                    "premises" => self.premises(g, &inner)?,
                    "infer" => self.inference(g, &inner)?,
                    "array" => self.array(g, &inner)?,
                    "lr" => {
                        if self.explicit_pair(g, &inner, false)? {
                            return Ok(());
                        }
                        // A paired norm is a single scalable group, even
                        // when its glyphs fit at the ordinary text size.
                        // Keep the closing bar inside the script nucleus.
                        if let [first, body @ .., last] = inner.as_slice()
                            && !body.is_empty()
                            && matches!(symbol(first), "||" | "‖")
                            && matches!(symbol(last), "||" | "‖")
                        {
                            self.push("<mrow><mo stretchy='true'>‖</mo>");
                            self.row(g, body)?;
                            self.push("<mo stretchy='true'>‖</mo></mrow>");
                            return Ok(());
                        }
                        // Only an explicit lr group can supply an invisible
                        // left edge. Keep literal pairs and x|_0 unchanged.
                        if let [body @ .., last] = inner.as_slice()
                            && !body.is_empty()
                            && symbol(last) == "|"
                            && symbol_at(body) != "|"
                        {
                            self.push("<mrow>");
                            self.row(g, body)?;
                            self.push("<mo stretchy='true'>|</mo></mrow>");
                        } else {
                            self.math_row(g, &inner, false, true)?;
                        }
                    }
                    "fixed" => {
                        self.explicit_pair(g, &inner, true)?;
                    }
                    "big" | "Big" | "bigg" | "Bigg" => {
                        let [T(t)] = inner.as_slice() else {
                            return Err(error(g, Cause::Arity));
                        };
                        let mark = match t.text() {
                            "brace.l" => "{",
                            "brace.r" => "}",
                            "bracket.l" => "[",
                            "bracket.r" => "]",
                            "paren.l" => "(",
                            "paren.r" => ")",
                            "angle.l" | "⟨" => "⟨",
                            "angle.r" | "⟩" => "⟩",
                            "floor.l" | "⌊" => "⌊",
                            "floor.r" | "⌋" => "⌋",
                            "ceil.l" | "⌈" => "⌈",
                            "ceil.r" | "⌉" => "⌉",
                            "bar" | "|" => "|",
                            "mid" | "∣" => "∣",
                            "norm" | "‖" => "‖",
                            "slash" => "/",
                            _ => return Err(unsupported(g)),
                        };
                        let size = match op {
                            "big" => "1.2em",
                            "Big" => "1.8em",
                            "bigg" => "2.4em",
                            _ => "3em",
                        };
                        self.push("<mo minsize='");
                        self.push(size);
                        self.push("' maxsize='");
                        self.push(size);
                        self.push("'>");
                        self.push(mark);
                        self.push("</mo>");
                    }
                    "" if strip && arguments(g) && !inner.is_empty() => self.row(g, &inner)?,
                    _ => {
                        let (l, r) = match op {
                            "" => delimiters(g).ok_or_else(|| unsupported(g))?,
                            "abs" | "vmat" => ("|", "|"),
                            "Vmat" => ("‖", "‖"),
                            "Bmat" => ("{", "}"),
                            "bmat" => ("[", "]"),
                            _ => ("(", ")"),
                        };
                        self.push("<mrow>");
                        self.token("mo", l);
                        if matches!(op, "mat" | "bmat" | "vmat" | "Vmat" | "Bmat") {
                            self.matrix(g, &inner, false)?;
                        } else if !op.is_empty() || !inner.is_empty() {
                            self.row(g, &inner)?;
                        }
                        self.token("mo", r);
                        self.push("</mrow>");
                    }
                }
            }
        }
        Ok(())
    }

    fn atom(&mut self, n: &Node, s: &str) -> Check<()> {
        if let Some(op) = relation(s) {
            self.token("mo", op);
            return Ok(());
        }
        let (tag, value) = match s {
            _ if let Some(arrow) = yu_syntax::yumark_negated_arrow(s) => {
                self.token("mo", &format!("{arrow}\u{338}"));
                return Ok(());
            }
            "space" => {
                // A control space uses the text font's word space even
                // in a script. Distinguish this from a six-mu kern.
                self.push("<mspace width='0.333333em' class='word'/>");
                return Ok(());
            }
            "thin" | "med" | "thick" | "negthin" => {
                self.push(match s {
                    "thin" => "<mspace width='0.166667em'/>",
                    "med" => "<mspace width='0.222222em'/>",
                    "thick" => "<mspace width='0.277778em'/>",
                    _ => "<mspace width='-0.166667em'/>",
                });
                return Ok(());
            }
            "quad" | "wide" => {
                self.push(if s == "quad" {
                    "<mspace width='1em'/>"
                } else {
                    "<mspace width='2em'/>"
                });
                return Ok(());
            }
            "mapsto" => ("mo", "↦"),
            // \bot and \perp share a glyph. Only the relation is an
            // operator. Keep the distinction for TeX export and spacing.
            "bot" => ("mi", "⊥"),
            "slash" => ("mo", "/"),
            // AMS \bmod is a binary operator. Unlike op("mod") it has
            // two fixed 5mu kerns, including in script styles.
            "bmod" => {
                self.push("<mo lspace='0.277778em' rspace='0.277778em'>mod</mo>");
                return Ok(());
            }
            // amsmath's mapping sign has explicit 2mu and 6mu skips.
            // Keep the distinction from a literal relation in MathML.
            "colon" => {
                self.push("<mo lspace='0.111111em' rspace='0.333333em'>:</mo>");
                return Ok(());
            }
            // amsmath adds 5mu to the ordinary 5mu relation space on
            // each side. Keep this one atom even inside a script.
            "iff" | "implies" | "impliedby" => {
                let arrow = yumark_math_symbol(s).ok_or_else(|| unsupported(n))?;
                self.push("<mo lspace='0.555556em' rspace='0.555556em'>");
                self.push(arrow.encode_utf8(&mut [0; 4]));
                self.push("</mo>");
                return Ok(());
            }
            "mid" => ("mo", "∣"),
            "sum" => ("mo", "∑"),
            "product" => ("mo", "∏"),
            "integral" => ("mo", "∫"),
            "dots" => {
                self.push("<mo class='dots'>…</mo>");
                return Ok(());
            }
            "emptyset.alt" => {
                self.push("<mo class='varnothing'>∅</mo>");
                return Ok(());
            }
            name if variant_limit(name) => {
                self.push("<mo form='prefix' movablelimits='true' class='");
                self.push(name);
                self.push("'>lim</mo>");
                return Ok(());
            }
            "infinity" | "oo" => ("mi", "∞"),
            "||" => ("mo", "‖"),
            "-" => ("mo", "−"),
            "\\$" => ("mo", "$"),
            "sin" | "cos" | "tan" | "log" | "exp" | "lim" | "min" | "max" => ("mi", s),
            _ if let Some(text) = text_atom(s) => ("mtext", text),
            _ if self.sans && s.bytes().all(|c| c.is_ascii_digit()) => {
                return self.letters(n, "sans", s);
            }
            _ if s.as_bytes()[0].is_ascii_digit() => ("mn", s),
            _ if let Some(value) = yumark_math_symbol(s) => {
                let tag = if value.is_alphabetic() { "mi" } else { "mo" };
                self.token(tag, value.encode_utf8(&mut [0; 4]));
                return Ok(());
            }
            _ if self.sans && s.bytes().all(|c| c.is_ascii_alphanumeric()) => {
                return self.letters(n, "sans", s);
            }
            _ if s.chars().count() > 1 => return Err(error(n, Cause::Unknown(s.into()))),
            _ if s.starts_with(char::is_alphabetic) => ("mi", s),
            _ => ("mo", s),
        };
        self.token(tag, value);
        Ok(())
    }
}

#[derive(Clone, Copy)]
enum Primary<'a> {
    Symbol(&'a str),
    OrdinaryBar(&'static str),
    Embed(&'a Node),
    Group(&'a str, &'a Node),
}

fn placeholder_bar(items: &[Item], at: usize, bar: &str) -> bool {
    let pair = |i| {
        matches!(items.get(i..i + 3), Some([l, op, r])
            if symbol(l) == bar && symbol(r) == bar && matches!(symbol(op), "dot" | "⋅"))
    };
    pair(at) || at >= 2 && pair(at - 2)
}

fn symbol_at(xs: &[Item]) -> &str {
    xs.first().map_or("", symbol)
}

fn take<'a>(n: &Node, xs: &mut &'a [Item]) -> Check<Primary<'a>> {
    let Some((head, tail)) = xs.split_first() else {
        return Err(unsupported(n));
    };
    *xs = tail;
    match head {
        N(g) if g.kind() == K::MathGroup => Ok(Primary::Group("", g)),
        N(e) if e.kind() == K::YmInlineRef => Ok(Primary::Embed(e)),
        T(t) => match t.text() {
            "underbrace" | "overbrace" | "xrightarrow" | "xleftarrow" | "xmapsto" | "op"
            | "limits" | "sqrt" | "root" | "mathcal" | "mathbb" | "mathtt" | "mathsf"
            | "hspace" | "cancel" | "boxed" | "bin" | "frac" | "abs" | "lr" | "fixed" | "big"
            | "Big" | "bigg" | "Bigg" | "mat" | "bmat" | "Bmat" | "vmat" | "Vmat" | "matrix"
            | "array" | "smallmatrix" | "psmallmatrix" | "bsmallmatrix" | "Bsmallmatrix"
            | "vsmallmatrix" | "Vsmallmatrix" | "cases" | "infer" | "premises" | "rcases"
            | "aligned" | "stack" | "substack" | "subarray" | "gathered" | "scr" | "frak"
            | "bold" | "bb" | "cal" | "mono" | "sans" | "italic" | "normal" | "upright"
            | "widehat" | "widetilde" | "bar" | "hat" | "tilde" | "arrow" | "overline"
            | "underline" => {
                let Some((N(g), rest)) = tail.split_first() else {
                    return Err(unsupported(n));
                };
                if !arguments(g) {
                    return Err(unsupported(n));
                }
                *xs = rest;
                let name = match t.text() {
                    "mathcal" => "cal",
                    "mathbb" => "bb",
                    "mathtt" => "mono",
                    "mathsf" => "sans",
                    op => op,
                };
                Ok(Primary::Group(name, g))
            }
            "gather" | "multline" | "split" | "^" | "_" | "/" => Err(unsupported(n)),
            s => Ok(Primary::Symbol(s)),
        },
        _ => Err(unsupported(n)),
    }
}

type Script<'a> = Option<(&'a str, Primary<'a>)>;
struct Factor<'a> {
    base: Primary<'a>,
    first: Script<'a>,
    second: Script<'a>,
}
impl<'a> Factor<'a> {
    fn read(n: &Node, xs: &mut &'a [Item]) -> Check<Self> {
        let base = take(n, xs)?;
        let mut script = || {
            let op = symbol_at(xs);
            if matches!(op, "_" | "^") {
                *xs = &xs[1..];
                Ok(Some((op, take(n, xs)?)))
            } else {
                Ok(None)
            }
        };
        Ok(Self {
            base,
            first: script()?,
            second: script()?,
        })
    }
}
