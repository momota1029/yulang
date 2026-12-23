use std::borrow::Cow;

/// Decode one ordinary text run after parsing. Structural tokens, raw
/// strings, link destinations, code and math never enter this function.
pub(crate) fn prose(text: &str) -> Cow<'_, str> {
    if !text.contains("--") {
        return Cow::Borrowed(text);
    }
    let mut out = String::with_capacity(text.len());
    for mut rest in text.split_inclusive(char::is_whitespace) {
        if rest.contains("://") || rest.contains("www.") || rest.contains("mailto:") {
            out.push_str(rest);
            continue;
        }
        while let Some((before, after)) = rest.split_once("--") {
            out.push_str(before);
            if let Some(tail) = after.strip_prefix('-') {
                out.push('—');
                rest = tail;
            } else {
                out.push('–');
                rest = after;
            }
        }
        out.push_str(rest);
    }
    Cow::Owned(out)
}
