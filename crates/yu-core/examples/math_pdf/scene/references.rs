//! Index the labels of the completed drawing stream, before breaking lines.
//! Both the counter policy and the exact text belong to the Yulang program.
use std::collections::BTreeMap;

pub(crate) struct Label<'a> {
    family: &'a str,
    pub text: &'a str,
    pub paragraph: usize,
    pub command: usize,
}

pub(crate) struct Index<'a> {
    entries: BTreeMap<&'a str, Label<'a>>,
    works: BTreeMap<&'a str, Label<'a>>,
    pub paragraphs: usize,
}

fn key(pair: &str) -> Result<(&str, &str), String> {
    pair.split_once(' ')
        .filter(|(family, name)| !family.is_empty() && !name.is_empty())
        .ok_or_else(|| "expected a reference family and name".into())
}

impl<'a> Index<'a> {
    pub fn read(commands: &'a str) -> Result<Self, String> {
        let mut entries = BTreeMap::new();
        let mut works = BTreeMap::new();
        let mut lines = commands.lines().enumerate().peekable();
        let mut count = 0usize;
        while let Some((i, command)) = lines.next() {
            let next = lines.peek().map_or("", |&(_, l)| l);
            if command == "paragraph"
                || command.starts_with("display ")
                || command.starts_with("sketch ")
                || command.starts_with("grid ")
            {
                count += 1;
            } else if let Some(name) = command.strip_prefix("work-anchor ") {
                let text = next
                    .strip_prefix("heading ")
                    .ok_or("expected citation mark")?;
                let paragraph = count.checked_sub(1).ok_or("work outside paragraph")?;
                works.insert(
                    name,
                    Label {
                        family: "",
                        text,
                        paragraph,
                        command: i + 1,
                    },
                );
            } else if let Some(pair) = command.strip_prefix("anchor ") {
                let (family, name) = key(pair)?;
                let (text, paragraph) = if let Some(text) = next.strip_prefix("heading ") {
                    (
                        text,
                        count.checked_sub(1).ok_or("heading outside paragraph")?,
                    )
                } else if let Some(text) = next.strip_prefix("tag ") {
                    (text, count)
                } else {
                    return Err(format!("anchor {name:?} has no heading or tag"));
                };
                let label = Label {
                    family,
                    text,
                    paragraph,
                    command: i + 1,
                };
                if let Some(old) = entries.insert(name, label) {
                    return Err(format!(
                        "duplicate label {name:?} at paragraphs {} and {} (commands {} and {})",
                        old.paragraph + 1,
                        paragraph + 1,
                        old.command,
                        i + 1
                    ));
                }
            } else if command.starts_with("tag ") && !next.starts_with("display ") {
                return Err(format!("tag without display at command {}", i + 1));
            }
        }
        Ok(Self {
            entries,
            works,
            paragraphs: count,
        })
    }

    pub fn work(&self, name: &str) -> Result<&Label<'a>, String> {
        self.works
            .get(name)
            .ok_or_else(|| format!("unknown bibliography key {name:?}"))
    }

    pub fn named(&self, name: &str) -> Result<&Label<'a>, String> {
        self.entries
            .get(name)
            .ok_or_else(|| format!("unknown label {name:?}"))
    }

    pub fn lookup(&self, pair: &str) -> Result<&Label<'a>, String> {
        let (family, name) = key(pair)?;
        let target = self.named(name)?;
        if family != target.family {
            return Err(format!(
                "label {name:?} belongs to {}, expected {family}",
                target.family
            ));
        }
        Ok(target)
    }
}

pub(crate) fn bottom(spec: &str) -> Result<(u32, &str, &str), &'static str> {
    let mut fields = spec.splitn(3, ' ');
    let size = fields
        .next()
        .and_then(|s| s.parse::<u32>().ok())
        .filter(|n| *n > 0)
        .ok_or("expected positive bottom text size")?;
    let mark = fields
        .next()
        .filter(|s| !s.is_empty())
        .ok_or("missing marker")?;
    let text = fields
        .next()
        .filter(|s| !s.is_empty())
        .ok_or("missing bottom text")?;
    Ok((size, mark, text))
}
