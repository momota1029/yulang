//! Outer display environments own numbering. Nested MathML tables are
//! matrices and stay inside the corresponding cell.
use super::{Index, escape, math};
use roxmltree::{Document, Node};

pub(super) fn render(xml: &str, index: &mut Index) -> Result<String, String> {
    render_as(xml, index, false)
}

pub(super) fn render_as(xml: &str, index: &mut Index, in_frame: bool) -> Result<String, String> {
    render_with_ink(xml, index, in_frame, &mut None)
}

// A color pop after the display would hide the last vertical skip
// from amsthm's \addvspace. Like the native renderer, paint a single
// formula inside math. The tag and anchor belong to the environment.
fn equation_ink(body: String, ink: &mut Option<[u8; 3]>) -> String {
    if let Some([r, g, b]) = ink.take() {
        format!(r"\textcolor[RGB]{{{r},{g},{b}}}{{{body}}}")
    } else {
        body
    }
}

/// Consume the ink only for a single math group. Separate display
/// rows with their own tags still need the outer scope.
pub(super) fn render_with_ink(
    xml: &str,
    index: &mut Index,
    in_frame: bool,
    ink: &mut Option<[u8; 3]>,
) -> Result<String, String> {
    let doc = Document::parse(xml).map_err(|e| format!("invalid display MathML: {e}"))?;
    let root = doc.root_element();
    if !root.has_tag_name("mtable") {
        let mut row = Row::default();
        let content = row.fragment(xml, root)?;
        row.cells.push(math::display_cell(&content)?);
        row.check(false, false)?;
        if row.aside.is_some() {
            return Err("intertext must be between equation rows".into());
        }
        if !in_frame && ink.is_none() && math::is_mathpar(root) {
            return Ok(environment("mathpar", true, &row.cells.remove(0)));
        }
        let mut body = equation_ink(row.cells.remove(0), ink);
        body.push_str(&row.tag(index)?);
        // A manual tag supplies its own anchor. Starting a numbered
        // equation first creates a second, unused destination with the
        // number that the next automatic equation will receive.
        return Ok(environment(
            "equation",
            row.numbered() && row.custom.is_none(),
            &body,
        ));
    }
    let split = root.attribute("data-split");
    let long = root.attribute("data-multline");
    let parent = root.attribute("data-branches");
    if [split, long, parent].into_iter().flatten().count() > 1 {
        return Err("conflicting equation groups".into());
    }
    for a in root.attributes() {
        if !matches!(
            a.name(),
            "columnalign" | "columnspacing" | "data-split" | "data-multline" | "data-branches"
        ) {
            return Err(format!("unsupported equation group attribute {}", a.name()));
        }
    }
    let mut rows = Vec::new();
    let mut group_number = false;
    let mut after_text = true;
    for tr in elements(root)? {
        if !tr.has_tag_name("mtr") {
            return Err("expected equation row".into());
        }
        let mut row = Row::default();
        for td in elements(tr)? {
            // tex_align moves the original split label after the row's
            // last cell. Keep it on that row and check conflicts as usual.
            if td.has_tag_name("label")
                && !row.cells.is_empty()
                && td.next_sibling_element().is_none()
            {
                row.fragment(xml, td)?;
                continue;
            }
            if !td.has_tag_name("mtd") {
                return Err("expected equation cell".into());
            }
            let mut content = String::new();
            for n in elements(td)? {
                content.push_str(&row.fragment(xml, n)?);
            }
            row.cells.push(math::display_cell(&content)?);
            if row.cells.len() == 1
                && td.next_sibling_element().is_none()
                && content.contains("<mtext")
            {
                row.prose = explanation(xml, td);
            }
        }
        if split.or(long) == Some("") && row.automatic.take().is_some() {
            if group_number {
                return Err("repeated numbered on an equation group".into());
            }
            group_number = true;
        }
        row.check(split.is_some() || long.is_some(), parent.is_some())?;
        if row.aside.is_some() && after_text {
            return Err("intertext must be between equation rows".into());
        }
        after_text = row.aside.is_some();
        rows.push(row);
    }
    if rows.is_empty() || after_text {
        return Err("expected equation row".into());
    }
    let aligned = rows.iter().any(|r| r.cells.len() > 1);
    // The Beamer compositor keeps a bare unnumbered multi-row
    // display in one box. Keep that boundary through \vsplit as well.
    let boxed = in_frame
        && parent.is_none()
        && rows.len() > 1
        && rows
            .iter()
            .all(|r| !r.numbered() && r.hidden.is_none() && r.aside.is_none());
    if let Some(name) = split.or(long).or(boxed.then_some("")) {
        let label = index.label(name, "equation", "")?;
        let mut body = rows
            .iter()
            .map(Row::line)
            .collect::<Vec<_>>()
            .join(" \\\\\n");
        if long.is_some() {
            if rows.len() < 2 || aligned {
                return Err("multline requires at least two single-cell rows".into());
            }
            return Ok(environment(
                "multline",
                group_number || !name.is_empty(),
                &format!("{body}{label}"),
            ));
        }
        if rows.len() > 1 || aligned {
            body = environment(if aligned { "aligned" } else { "gathered" }, true, &body);
        }
        let body = equation_ink(body, ink);
        return Ok(environment(
            "equation",
            group_number || !name.is_empty(),
            &format!("{body}{label}"),
        ));
    }

    let numbered = parent.is_some() || rows.iter().any(Row::numbered);
    let mut body = String::new();
    for (i, row) in rows.iter().enumerate() {
        if let Some(text) = &row.aside {
            body.push_str(&format!("\\intertext{{{}}}\n", escape(text)?));
            continue;
        }
        // A stand-alone line of prose between aligned rows must not
        // widen the left column of every equation in the alignment.
        if parent.is_none()
            && !row.numbered()
            && row.hidden.is_none()
            && i > 0
            && rows[i - 1].cells.len() > 1
            && rows.get(i + 1).is_some_and(|r| r.cells.len() > 1)
            && let Some(text) = &row.prose
        {
            body.push_str(&format!("\\intertext{{{text}}}\n"));
            continue;
        }
        body.push_str(&row.line());
        body.push_str(&row.tag(index)?);
        if numbered && parent.is_none() && !row.numbered() {
            body.push_str("\\notag")
        }
        if i + 1 < rows.len() {
            body.push_str(" \\\\\n")
        }
    }
    let group = environment(if aligned { "align" } else { "gather" }, numbered, &body);
    if let Some(name) = parent {
        let label = index.label(name, "equation", "")?;
        // LaTeX's \alph stops at z. Yumark continues with aa, ab, etc.
        let alphabet = if rows.len() > 26 {
            // Hyperref maintains its own suffix in link destinations.
            r"\ExplSyntaxOn
\renewcommand{\theequation}{\theparentequation\int_to_alph:n{\value{equation}}}
\ifdefined\theHparentequation
  \def\theHequation{\theHparentequation\int_to_alph:n{\value{equation}}}
\fi
\ExplSyntaxOff
"
        } else {
            ""
        };
        Ok(environment(
            "subequations",
            true,
            &format!("{label}\n{alphabet}{group}"),
        ))
    } else {
        Ok(group)
    }
}

fn elements<'a, 'i>(n: Node<'a, 'i>) -> Result<Vec<Node<'a, 'i>>, String> {
    if n.children()
        .any(|x| !x.is_element() && !(x.is_text() && x.text().unwrap_or("").trim().is_empty()))
    {
        return Err("unexpected text outside equation cells".into());
    }
    Ok(n.children().filter(Node::is_element).collect())
}

// An imported explanation can include inline mathematics. Only unwrap
// a plain outer row. A short label, styled equation or nested mtext
// belongs to the math expression and keeps its original spelling.
fn explanation(xml: &str, mut cell: Node<'_, '_>) -> Option<String> {
    while let [only] = elements(cell).ok()?.as_slice() {
        if !only.has_tag_name("mrow") || only.attributes().len() != 0 {
            break;
        }
        cell = *only;
    }
    let parts = elements(cell).ok()?;
    if !parts.first()?.has_tag_name("mtext") || !parts.last()?.has_tag_name("mtext") {
        return None;
    }
    let mut out = String::new();
    let mut formula = String::new();
    let mut prose = false;
    for part in parts {
        if part.has_tag_name("mtext") {
            if !formula.is_empty() {
                out.push('$');
                out.push_str(&math::formula(&formula).ok()?);
                out.push('$');
                formula.clear();
            }
            let text = part.text()?;
            prose |= text
                .trim()
                .contains([' ', '、', '。', '，', '．', ',', '.', ':', '：']);
            out.push_str(&math::human_text(text).ok()?);
        } else {
            formula.push_str(&xml[part.range()]);
        }
    }
    prose.then_some(out)
}

fn environment(name: &str, numbered: bool, body: &str) -> String {
    let star = if numbered { "" } else { "*" };
    format!("\\begin{{{name}{star}}}\n{body}\n\\end{{{name}{star}}}")
}

#[derive(Default)]
struct Row {
    cells: Vec<String>,
    label: Option<String>,
    automatic: Option<String>,
    custom: Option<String>,
    plain: bool,
    hidden: Option<String>,
    aside: Option<String>,
    prose: Option<String>,
}

impl Row {
    fn fragment(&mut self, xml: &str, n: Node<'_, '_>) -> Result<String, String> {
        let range = n.range();
        let mut plain = String::new();
        let mut at = range.start;
        for child in n.descendants().filter(Node::is_element) {
            let name = child.tag_name().name();
            let slot = match name {
                "label" => &mut self.label,
                "numbered" => &mut self.automatic,
                "tag" | "plain-tag" => {
                    self.plain = name == "plain-tag";
                    &mut self.custom
                }
                "notag" => &mut self.hidden,
                "intertext" => &mut self.aside,
                _ => continue,
            };
            let value = child.text().unwrap_or("");
            if slot.is_some()
                || value.is_empty()
                || child.children().any(|x| !x.is_text())
                || child.attributes().len() != 0
            {
                return Err(format!("invalid or repeated equation {name}"));
            }
            *slot = Some(value.into());
            plain.push_str(&xml[at..child.range().start]);
            at = child.range().end;
        }
        plain.push_str(&xml[at..range.end]);
        Ok(plain)
    }

    fn numbered(&self) -> bool {
        self.label.is_some() || self.automatic.is_some() || self.custom.is_some()
    }

    fn check(&self, grouped: bool, branch: bool) -> Result<(), String> {
        if grouped && self.label.is_some() {
            return Err("row label inside a grouped equation".into());
        }
        if (grouped || branch)
            && (self.custom.is_some()
                || self.automatic.is_some()
                || self.hidden.is_some()
                || self.aside.is_some())
        {
            return Err("row directive inside a numbered group".into());
        }
        if self.automatic.is_some() && self.custom.is_some() {
            return Err("numbered conflicts with tag".into());
        }
        if self.hidden.is_some() && self.numbered() {
            return Err("notag conflicts with numbered, tag or label".into());
        }
        let empty = self.cells.iter().all(|s| s.trim().is_empty());
        if self.aside.is_some() {
            if !empty || self.cells.len() != 1 || self.hidden.is_some() || self.numbered() {
                return Err("intertext must occupy its own row".into());
            }
        } else if empty {
            return Err("empty equation row".into());
        }
        Ok(())
    }

    fn line(&self) -> String {
        let line = self.cells.join(" & ");
        // A raw '[' after a row break starts a TeX spacing argument.
        if line.starts_with('[') {
            format!("{{}}{line}")
        } else {
            line
        }
    }

    fn tag(&self, index: &mut Index) -> Result<String, String> {
        let mut out = String::new();
        if let Some(tag) = &self.custom {
            let star = if self.plain { "*" } else { "" };
            out.push_str(&format!("\\tag{star}{{{}}}", tag_text(tag)?));
        }
        if let Some(name) = &self.label {
            out.push_str(&index.label(name, "equation", "")?);
        }
        Ok(out)
    }
}

// Keep the math islands that distinguish a text * from an asterisk
// operator and a subscript from a series of individually lowered digits.
// Everything else is ordinary escaped text, never a TeX command.
fn tag_text(mut text: &str) -> Result<String, String> {
    let mut out = String::new();
    while let Some(at) = text.find(|c| matches!(c, '∗' | '₀'..='₉')) {
        out.push_str(&escape(&text[..at])?);
        text = &text[at..];
        let stars = text.starts_with('∗');
        let end = text
            .find(|c| {
                if stars {
                    c != '∗'
                } else {
                    !('₀'..='₉').contains(&c)
                }
            })
            .unwrap_or(text.len());
        let chars = text[..end].chars();
        out.push('$');
        if stars {
            out.extend(chars.map(|_| '*'));
        } else {
            let group = end > '₀'.len_utf8();
            out.push_str(if group { "_{" } else { "_" });
            out.extend(chars.map(|c| char::from(b'0' + (u32::from(c) - 0x2080) as u8)));
            if group {
                out.push('}');
            }
        }
        out.push('$');
        text = &text[end..];
    }
    out.push_str(&escape(text)?);
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::{Index, render, render_with_ink};

    fn table(attr: &str, lines: &[&[&str]]) -> String {
        let mut xml = format!("<mtable {attr} columnspacing='0em' columnalign='right left'>");
        for line in lines {
            xml.push_str("<mtr>");
            for c in *line {
                xml.push_str(&format!("<mtd><mrow>{c}</mrow></mtd>"));
            }
            xml.push_str("</mtr>");
        }
        format!("{xml}</mtable>")
    }

    #[test]
    fn a_single_display_paints_only_its_formula_before_the_tag_and_label() {
        let a = "<mi>a</mi>";
        for (directives, suffix) in [
            ("<numbered>1</numbered>", ""),
            ("<tag>A</tag>", r"\tag{A}"),
            ("<label>row</label>", r"\label{row}"),
            (
                "<plain-tag>B</plain-tag><label>p</label>",
                r"\tag*{B}\label{p}",
            ),
        ] {
            let xml = format!("<mrow>{a}{directives}</mrow>");
            let mut ink = Some([9, 80, 156]);
            let tex = render_with_ink(&xml, &mut Index::default(), false, &mut ink).unwrap();
            assert_eq!(ink, None, "{tex}");
            assert_eq!(
                tex.lines().nth(1).unwrap(),
                format!(r"\textcolor[RGB]{{9,80,156}}{{a}}{suffix}")
            );
        }
        let mut ink = Some([9, 80, 156]);
        let xml = table("data-split='later'", &[&[a]]);
        let tex = render_with_ink(&xml, &mut Index::default(), false, &mut ink).unwrap();
        assert_eq!(ink, None);
        assert!(
            tex.contains(r"\textcolor[RGB]{9,80,156}{a}\label{later}"),
            "{tex}"
        );
        let mut ink = Some([9, 80, 156]);
        let xml = table("", &[&[a, a], &[a, a]]);
        let tex = render_with_ink(&xml, &mut Index::default(), false, &mut ink).unwrap();
        assert_eq!(ink, Some([9, 80, 156]), "{tex}");
        assert!(!tex.contains(r"\textcolor"), "{tex}");
    }

    #[test]
    fn automatic_numbers_use_the_environment_counter_without_labels() {
        let a = "<mi>a</mi><numbered>1</numbered>";
        let b = "<mi>b</mi>";
        let single = format!("<mrow>{a}</mrow>");
        let tex = |xml: &str| render(xml, &mut Index::default()).unwrap();
        assert_eq!(tex(&single), "\\begin{equation}\na\n\\end{equation}");
        let rows = &[&[b][..], &[a][..]];
        let mixed = tex(&table("", rows));
        assert!(mixed.contains("\\begin{gather}\nb\\notag"));
        assert!(!mixed.contains("label"));
        let split = tex(&table("data-split=''", rows));
        assert!(split.starts_with(r"\begin{equation}"));
        assert!(split.contains(r"\begin{gathered}"));
        assert!(!split.contains("label"));
        let long = tex(&table("data-multline=''", rows));
        assert!(long.starts_with(r"\begin{multline}"));
        for extra in ["<tag>X</tag>", "<notag>1</notag>", "<numbered>1</numbered>"] {
            let bad = format!("<mrow>{a}{extra}</mrow>");
            assert!(render(&bad, &mut Index::default()).is_err());
        }
        for attr in ["data-split='x'", "data-branches='x'"] {
            assert!(render(&table(attr, rows), &mut Index::default()).is_err());
        }
    }

    #[test]
    fn explanatory_sentences_do_not_participate_in_alignment_widths() {
        let pair = &["<mi>x</mi>", "<mo>=</mo><mi>y</mi>"][..];
        let prose = "<mtext>Apply the same </mtext><mi>f</mi><mtext> to both sides.</mtext>";
        let group = table("", &[pair, &[prose], pair, &["<mtext>or</mtext>"], pair]);
        let tex = render(&group, &mut Index::default()).unwrap();
        assert!(tex.contains(r"\intertext{Apply the same $f$ to both sides.}"));
        assert!(tex.contains(r"\text{or}"));
        let group = table("", &[pair, &[&format!("{prose}<label>a</label>")], pair]);
        let tex = render(&group, &mut Index::default()).unwrap();
        assert!(!tex.contains(r"\intertext"));
        assert!(tex.contains(r"\label{a}"));
    }

    #[test]
    fn plain_and_grouped_equations_only_number_named_displays() {
        let mut index = Index::default();
        let a = "<mi>a</mi>";
        let b = "<mo>=</mo><mi>b</mi>";
        assert_eq!(
            render("<mrow><mi>x</mi></mrow>", &mut index).unwrap(),
            "\\begin{equation*}\nx\n\\end{equation*}"
        );
        let split = table("data-split='step'", &[&[a, b, a, b], &["", b]]);
        let tex = render(&split, &mut index).unwrap();
        assert!(tex.contains("\\begin{equation}\n\\begin{aligned}\na & = b & a & = b"));
        assert!(tex.contains(r"\end{aligned}\label{step}"));
        assert!(render(&split, &mut index).is_err());
        let long = table("data-multline='run'", &[&[a], &[b]]);
        assert!(
            render(&long, &mut index)
                .unwrap()
                .contains("\\label{run}\n\\end{multline}")
        );
        let anon = table("data-split=''", &[&[a], &[a]]);
        assert!(
            render(&anon, &mut index)
                .unwrap()
                .contains("\\begin{equation*}\n\\begin{gathered}")
        );
    }

    #[test]
    fn plain_tags_omit_parentheses_and_share_one_slot_with_ordinary_tags() {
        let row = |tags: &str| format!("<mrow><mi>x</mi>{tags}<label>p</label></mrow>");
        for (tag, expected) in [
            ("plain-tag", r"\tag*{A\&B}\label{p}"),
            ("tag", r"\tag{A\&B}\label{p}"),
        ] {
            let xml = row(&format!("<{tag}>A&amp;B</{tag}>"));
            let tex = render(&xml, &mut Index::default()).unwrap();
            assert!(tex.starts_with(r"\begin{equation*}"));
            assert!(tex.contains(expected));
        }
        for conflict in [
            "<plain-tag>A</plain-tag><tag>B</tag>",
            "<tag>B</tag><plain-tag>A</plain-tag>",
            "<plain-tag>A</plain-tag><notag>1</notag>",
        ] {
            assert!(render(&row(conflict), &mut Index::default()).is_err());
        }
    }

    #[test]
    fn literal_tags_distinguish_math_stars_and_group_subscript_digits() {
        for (raw, tex) in [
            ("*", r"\tag{*}"),
            ("∗", r"\tag{$*$}"),
            ("BI₁", r"\tag{BI$_1$}"),
            ("A&amp;B₀₂#∗∗", r"\tag{A\&B$_{02}$\#$**$}"),
        ] {
            let xml = format!("<mrow><mi>x</mi><tag>{raw}</tag></mrow>");
            let out = render(&xml, &mut Index::default()).unwrap();
            assert!(out.contains(tex), "{out}");
        }
    }

    #[test]
    fn directives_attach_to_the_whole_row_not_a_nested_matrix() {
        let row = "<mtable><mtr><mtd><mi>a</mi></mtd><mtd><mi>b</mi></mtd></mtr></mtable>";
        let xml = table(
            "",
            &[
                &[row, "<mo>=</mo><mn>1</mn><label>one</label>"],
                &["<intertext>A &amp; B</intertext>"],
                &["<mi>x</mi>", "<mo>=</mo><mn>2</mn><notag>1</notag>"],
                &[
                    "<mi>y</mi><tag>K</tag>",
                    "<mo>=</mo><mn>3</mn><label>last</label>",
                ],
            ],
        );
        let tex = render(&xml, &mut Index::default()).unwrap();
        assert!(tex.contains(r"\end{matrix} & = 1\label{one}"));
        assert!(tex.contains(r"\intertext{A \& B}"));
        assert!(tex.contains(r"x & = 2\notag"));
        assert!(tex.contains(r"y & = 3\tag{K}\label{last}"));
    }

    #[test]
    fn branches_label_the_parent_and_number_even_unnamed_children() {
        let xml = table(
            "data-branches='group'",
            &[&["<mi>x</mi><label>one</label>"], &["<mi>y</mi>"]],
        );
        let tex = render(&xml, &mut Index::default()).unwrap();
        assert!(
            tex.contains("\\begin{subequations}\n\\label{group}\n\\begin{gather}\nx\\label{one}")
        );
        assert!(!tex.contains("\\notag"));
        let many = table("data-branches=''", &vec![&["<mi>a</mi>"][..]; 27]);
        let tex = render(&many, &mut Index::default()).unwrap();
        assert!(tex.contains(r"\int_to_alph:n"));
        assert!(tex.contains(r"\theHparentequation"));
    }

    #[test]
    fn split_row_label_is_checked_and_belongs_to_the_whole_row() {
        let xml = "<mtable><mtr><mtd><mi>a</mi></mtd><mtd><mi>b</mi></mtd><label>ab</label></mtr></mtable>";
        let out = render(xml, &mut Index::default()).unwrap();
        assert!(out.contains(r"a & b\label{ab}"));
        for bad in [
            xml.replace("<mi>b</mi>", "<mi>b</mi><label>other</label>"),
            xml.replace("</mtr>", "<mtd><mi>c</mi></mtd></mtr>"),
            xml.replace("ab</label>", "<mi>a</mi></label>"),
            xml.replace("<label>ab</label>", "<mi>bad</mi>"),
        ] {
            assert!(render(&bad, &mut Index::default()).is_err());
        }
    }

    #[test]
    fn invalid_directives_never_drop_a_label_silently() {
        for xml in [
            table("data-split='all'", &[&["<mi>x</mi><label>part</label>"]]),
            table("data-branches=''", &[&["<mi>x</mi><tag>K</tag>"]]),
            table("", &[&["<intertext>first</intertext>"], &["<mi>x</mi>"]]),
            "<mrow><mi>a</mi><label>a</label><notag>1</notag></mrow>".into(),
            "<mrow><mi>a</mi><label>a</label><label>b</label></mrow>".into(),
        ] {
            assert!(render(&xml, &mut Index::default()).is_err(), "{xml}");
        }
    }
}
