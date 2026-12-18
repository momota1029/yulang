//! Primitive formatting, §3.1. Keep role selection separate from the
//! scalar-counted layout of Fresh.ScriptFormat. The VM reads a compiled
//! descriptor. It never parses a field while running a loop or a resume.
use super::{Deserialize, Serialize, Value};

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Deserialize, Serialize)]
pub enum Kind {
    #[default]
    Display,
    Debug,
    Lower,
    Upper,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Deserialize, Serialize)]
pub enum Align {
    Left,
    #[default]
    Right,
    Center,
}

#[derive(Clone, Debug, Default, PartialEq, Eq, Deserialize, Serialize)]
pub struct Format {
    pub kind: Kind,
    pub align: Align,
    pub fill: Option<char>,
    pub plus: bool,
    pub alternate: bool,
    pub zero: bool,
    pub width: usize,
    pub precision: Option<usize>,
}

impl Format {
    pub(crate) fn integer(&self) -> bool {
        matches!(self.kind, Kind::Lower | Kind::Upper)
    }

    pub(super) fn render(&self, value: &Value) -> Option<Value> {
        let (head, body) = match (self.kind, value) {
            (Kind::Lower, Value::Num(x)) => ("0x", format!("{x:x}")),
            (Kind::Upper, Value::Num(x)) => ("0X", format!("{x:X}")),
            (Kind::Lower | Kind::Upper, _) => return None,
            (Kind::Debug, Value::Text(t)) => ("", format!("{t:?}")),
            (_, x) => ("", x.to_string()),
        };
        let head = if self.alternate { head } else { "" };
        self.layout(head, &body).map(|s| Value::Text(s.into()))
    }

    // Prefix, clipping order, default alignment and centered remainder
    // follow yulang2-oracle:lib/std/core/fmt.yu.
    fn layout(&self, head: &str, body: &str) -> Option<String> {
        let body = match self.precision.and_then(|n| body.char_indices().nth(n)) {
            Some((end, _)) => &body[..end],
            None => body,
        };
        let sign = if self.plus && !body.starts_with('-') {
            "+"
        } else {
            ""
        };
        let size = sign.len() + head.len() + body.chars().count();
        let missing = self.width.saturating_sub(size);
        let (before, inside, after) = match self.align {
            Align::Left => (0, 0, missing),
            Align::Center => (missing / 2, 0, missing - missing / 2),
            Align::Right if self.zero => (0, missing, 0),
            Align::Right => (missing, 0, 0),
        };
        let fill = self.fill.unwrap_or(if self.zero { '0' } else { ' ' });
        let bytes = missing
            .checked_mul(fill.len_utf8())?
            .checked_add(body.len() + sign.len() + head.len())?;
        let mut out = String::new();
        out.try_reserve_exact(bytes).ok()?;
        out.extend(std::iter::repeat_n(fill, before));
        out.push_str(sign);
        out.push_str(head);
        out.extend(std::iter::repeat_n(fill, inside));
        out.push_str(body);
        out.extend(std::iter::repeat_n(fill, after));
        Some(out)
    }
}
