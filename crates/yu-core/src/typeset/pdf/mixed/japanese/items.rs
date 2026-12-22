//! enumitem label formats on native list items. The numbers are computed
//! after edits, and the marker is outside the text measure.
#[derive(Clone, PartialEq)]
pub(super) struct Item {
    pub first: bool,
    pub left: f32,
    pub sep: f32,
    pub label: String,
    pub em: f32,
    style: String,
    start: u32,
}

impl Item {
    pub fn read(first: bool, data: &str) -> Result<Self, &'static str> {
        let mut words = data.split_ascii_whitespace();
        let style = words.next().ok_or("missing label style")?;
        if !matches!(
            style,
            "bullet" | "decimal" | "alpha" | "Alpha" | "alpha-dot" | "paren" | "right"
        ) {
            return Err("invalid list marker");
        }
        let mut take = |limit| {
            words
                .next()
                .and_then(|s| s.parse::<u32>().ok())
                .filter(|&n| n <= limit)
                .ok_or("invalid list option")
        };
        let left = take(288000)? as f32 / 1000.;
        let sep = take(288000)? as f32 / 1000.;
        let start = take(100001)?;
        if words.next().is_some() || start == 0 || left <= 0. {
            return Err("invalid list dimensions");
        }
        Ok(Self {
            first,
            left,
            sep,
            start,
            em: 0.,
            label: String::new(),
            style: style.into(),
        })
    }
    pub fn number(&mut self, counter: &mut u32, em: f32) {
        if self.first || *counter == 0 {
            *counter = self.start;
        }
        self.em = em;
        let n = *counter;
        let c = char::from(b'a' + ((n - 1) % 26) as u8);
        self.label = match self.style.as_str() {
            "alpha" => format!("({c})"),
            "Alpha" => format!("({})", c.to_ascii_uppercase()),
            "alpha-dot" => format!("{c}."),
            "paren" => format!("({n})"),
            "right" => format!("{n})"),
            "bullet" => "•".into(),
            _ => format!("{n}."),
        };
        *counter = counter.saturating_add(1);
    }
}
