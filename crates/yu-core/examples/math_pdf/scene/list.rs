//! List tree shared by HTML and the native paragraph builder. The
//! writer counts grouped items. Plain Markdown uses start + index, so
//! an explicit label must be discounted at its own nesting level.
use std::borrow::Cow;

struct Level {
    ordered: bool,
    omitted: usize,
}

#[derive(Default)]
pub(crate) struct Lists {
    levels: Vec<Level>,
}

pub(crate) struct Item<'a> {
    pub depth: usize,
    pub number: Option<Cow<'a, str>>,
    pub child: bool,
    pub new_group: bool,
    label: Label,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Label {
    Bullet,
    Description,
    Custom,
    Decimal,
    Parentheses,
    Right,
    Roman(bool),
    Alpha { upper: bool, dot: bool },
}

impl Label {
    pub(crate) fn read(style: &str) -> Result<Self, &'static str> {
        Ok(match style {
            "bullet" => Self::Bullet,
            "description" => Self::Description,
            "custom" => Self::Custom,
            "decimal" | "1." => Self::Decimal,
            "ams" | "(1)" => Self::Parentheses,
            "1)" => Self::Right,
            "(i)" | "(I)" => Self::Roman(style == "(I)"),
            "(a)" | "(A)" | "a." | "A." => Self::Alpha {
                upper: style.contains('A'),
                dot: style.ends_with('.'),
            },
            _ => return Err("invalid list label"),
        })
    }

    fn marker(self, number: &str) -> Result<String, &'static str> {
        let ordinal = || number.parse::<usize>().ok().filter(|n| *n != 0);
        Ok(match self {
            Self::Bullet => "•".into(),
            Self::Description | Self::Custom => String::new(),
            Self::Decimal => format!("{number}."),
            Self::Parentheses => format!("({number})"),
            Self::Right => format!("{number})"),
            Self::Roman(upper) => {
                let mut n = ordinal()
                    .filter(|&n| n < 4000)
                    .ok_or("invalid Roman numeral")?;
                let mut s = String::new();
                for (value, digits) in [
                    (1000, "m"),
                    (900, "cm"),
                    (500, "d"),
                    (400, "cd"),
                    (100, "c"),
                    (90, "xc"),
                    (50, "l"),
                    (40, "xl"),
                    (10, "x"),
                    (9, "ix"),
                    (5, "v"),
                    (4, "iv"),
                    (1, "i"),
                ] {
                    while n >= value {
                        n -= value;
                        s.push_str(digits);
                    }
                }
                if upper {
                    s.make_ascii_uppercase();
                }
                format!("({s})")
            }
            Self::Alpha { upper, dot } => {
                let n = ordinal()
                    .filter(|&n| n <= 26)
                    .ok_or("invalid alphabetic list number")?;
                let c = char::from(if upper { b'A' } else { b'a' } + (n - 1) as u8);
                if dot {
                    format!("{c}.")
                } else {
                    format!("({c})")
                }
            }
        })
    }
}

impl Lists {
    pub fn item<'a>(&mut self, spec: &'a str) -> Result<Item<'a>, &'static str> {
        let (depth, mark) = spec.split_once(' ').ok_or("invalid list item")?;
        let decimal = |s: &str| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit());
        if !decimal(depth) {
            return Err("invalid list depth");
        }
        let depth = depth.parse::<usize>().map_err(|_| "invalid list depth")?;
        if depth > self.levels.len() {
            return Err("list item skips a nesting level");
        }
        let (mark, style) = mark
            .split_once(' ')
            .map_or((mark, None), |(n, s)| (n, Some(s)));
        let number = match mark {
            "-" => None,
            n if decimal(n) => Some(n),
            _ => return Err("invalid list marker"),
        };
        let label = match style {
            Some(style) => {
                let label = Label::read(style)?;
                if label != Label::Custom
                    && matches!(label, Label::Bullet | Label::Description) != number.is_none()
                {
                    return Err("list marker does not match list style");
                }
                if let Some(n) = number {
                    label.marker(n)?;
                }
                label
            }
            None => Label::Decimal,
        };
        let child = depth != 0 && depth == self.levels.len();
        let ordered = number.is_some();
        let new_group = self
            .levels
            .get(depth)
            .is_none_or(|level| level.ordered != ordered);
        let omitted = if new_group {
            0
        } else {
            self.levels[depth].omitted
        };
        let number = match number {
            Some(n) if style.is_none() && omitted > 0 => {
                let ordinal = n
                    .parse::<num_bigint::BigUint>()
                    .map_err(|_| "invalid list number")?;
                if ordinal < omitted.into() {
                    return Err("invalid list number");
                }
                Some(Cow::Owned((ordinal - omitted).to_string()))
            }
            n => n.map(Cow::Borrowed),
        };
        self.levels.truncate(depth);
        self.levels.push(Level {
            ordered,
            omitted: omitted + usize::from(label == Label::Custom),
        });
        Ok(Item {
            depth,
            number,
            child,
            new_group,
            label,
        })
    }

    pub fn end(&mut self) -> Result<(), &'static str> {
        if self.levels.is_empty() {
            return Err("list-end outside list");
        }
        self.levels.clear();
        Ok(())
    }
}

impl Item<'_> {
    pub fn label(&self) -> String {
        match self.number.as_deref() {
            Some(n) => self.label.marker(n).expect("validated list marker"),
            None if matches!(self.label, Label::Description | Label::Custom) => String::new(),
            None => ["•", "◦", "■"][self.depth % 3].into(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::Scene;

    #[test]
    fn plain_list_custom_labels_do_not_consume_numbers_or_leak_across_depths() {
        let mut lists = super::Lists::default();
        for (spec, expected) in [
            ("0 1", "1."),
            ("0 2 custom", ""),
            ("1 4 custom", ""),
            ("1 5", "4."),
            ("0 3", "2."),
            ("1 4", "4."),
            ("0 4 custom", ""),
            ("0 5", "3."),
        ] {
            assert_eq!(lists.item(spec).unwrap().label(), expected);
        }
        lists.end().unwrap();
        assert_eq!(lists.item("0 7").unwrap().label(), "7.");
    }

    #[test]
    fn grouped_labels_and_limits_are_checked_before_rendering() {
        let mut lists = super::Lists::default();
        for (spec, wanted) in [
            ("0 4 (i)", "(iv)"),
            ("0 9 (I)", "(IX)"),
            ("0 3 (a)", "(c)"),
            ("0 1 A.", "A."),
            ("0 6 ams", "(6)"),
            ("0 7", "7."),
            ("0 2 1)", "2)"),
            ("0 - description", ""),
            ("0 - custom", ""),
            ("0 2 custom", ""),
        ] {
            assert_eq!(lists.item(spec).unwrap().label(), wanted);
        }
        for spec in [
            "0 4000 (i)",
            "0 27 (a)",
            "0 8 bullet",
            "0 - (1)",
            "0 1 invalid",
        ] {
            assert!(lists.item(spec).is_err());
        }
    }

    #[test]
    fn list_parent_keeps_its_child_but_long_items_can_break() {
        let input = concat!(
            "block left 20 0\nitem 0 1\nparagraph\ntext Parent\n",
            "item 1 -\nparagraph\ntext Child\n",
            "item 0 2\nparagraph\ntext Peer\nlist-end\n",
            "paragraph\nanchor section tail\nheading Tail"
        );
        let (_, p) = Scene::flow(input, &[], 8).unwrap();
        assert_eq!(p.len(), 4);
        assert!(p[0].keep_next);
        assert!(!p[1].keep_next && !p[2].keep_next);
        assert!(
            p[..3]
                .iter()
                .all(|item| !item.keep_whole && item.block.indent == 0)
        );
        assert_eq!(p[3].block.indent, 20);
        let index = super::super::references::Index::read(input).unwrap();
        assert_eq!(index.lookup("section tail").unwrap().paragraph, 3);
    }

    #[test]
    #[ignore = "set YUMARK_LIST_FONT to HaranoAjiMincho-Regular.otf"]
    fn list_wrapping_pagination_and_cache_use_the_widest_sibling() {
        use yu_core::typeset::pdf::{
            Settings,
            mixed::{BookTrace, LineCache, book::Book, layout_book, pdf_target},
        };
        let data = [std::fs::read(std::env::var_os("YUMARK_LIST_FONT").unwrap())
            .unwrap()
            .into()];
        let book = Book::symmetric(Settings {
            width: 110.,
            height: 100.,
            margin_x: 8.,
            margin_y: 8.,
            size: 10.,
            leading: 16.,
            folios: false,
            japanese: true,
            ..Settings::default()
        });
        let mut cache = LineCache::default();
        let mut layout = |number| {
            let commands = format!(
                "item 0 9\nparagraph\ntext 親\nitem 1 -\nparagraph\ntext 子\nitem 0 {number}\nparagraph\ntext {}\nlist-end\nparagraph\ntext 末",
                "あ".repeat(96)
            );
            let (_, p) = Scene::flow(&commands, &[], 8).unwrap();
            let mut hits = Vec::new();
            layout_book(
                &p,
                &data,
                &book,
                0.,
                1024,
                pdf_target(|_, _, _, _, _, _| {}),
                BookTrace {
                    placements: Some(&mut |p| hits.push(p)),
                    phase: &mut |_| {},
                },
                Some(&mut cache),
            )
            .unwrap();
            assert_eq!(hits.len(), 99);
            assert_eq!(hits[0].page, hits[1].page);
            assert!(hits[0].left < hits[1].left);
            assert_eq!(hits[0].left, hits[2].left);
            assert!(hits[2].page < hits[97].page);
            assert_eq!(hits[98].left, 8.);
            for row in hits[1..98].windows(2) {
                if row[1].row != row[0].row || row[1].page != row[0].page {
                    assert_eq!(row[1].left, hits[2].left);
                }
            }
            (hits[0].left, hits[1].left)
        };
        let compact = layout(10);
        let wide = layout(100);
        assert!(wide.0 > compact.0 && wide.1 > compact.1);
        assert_eq!(compact, layout(10));
    }
}
