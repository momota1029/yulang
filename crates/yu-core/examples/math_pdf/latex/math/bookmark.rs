//! A heading needs a text spelling in the PDF outline. Build it from the
//! same validated atoms as the formula, before any TeX macros are emitted.
use super::super::super::scene::bookmarks::math;
use super::Element;

pub(super) fn text(node: Element<'_>) -> String {
    let plain = math::plain(node);
    let mut out = String::new();
    for c in plain.trim().chars() {
        match c {
            '\\' => out.push_str(r"\textbackslash{}"),
            '~' => out.push_str(r"\textasciitilde{}"),
            '^' => out.push_str(r"\textasciicircum{}"),
            '{' | '}' | '$' | '%' | '#' | '&' | '_' => {
                out.push('\\');
                out.push(c);
            }
            '\n' | '\t' | '\r' => out.push(' '),
            _ => out.push(c),
        }
    }
    out
}

#[test]
fn scripts_and_fractions_have_textual_boundaries() {
    let heading = super::heading(concat!(
        "<msubsup><mi>D</mi><mi>A</mi><mtext>all</mtext></msubsup>",
        "<mo>=</mo><mfrac><mrow><mi>x</mi><mo>+</mo><mi>y</mi></mrow><mn>2</mn></mfrac>"
    ))
    .unwrap();
    assert!(
        heading.ends_with(r"{D\_A\textasciicircum{}all=(x+y)/2}"),
        "{heading}"
    );
}
