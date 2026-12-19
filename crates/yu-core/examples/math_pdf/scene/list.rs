//! The writer resolves numbering. This cursor only checks the list tree,
//! shared by the HTML serializer and the native paragraph builder.
#[derive(Default)]
pub(crate) struct Lists {
    kinds: Vec<bool>,
}

pub(crate) struct Item<'a> {
    pub depth: usize,
    pub number: Option<&'a str>,
    pub child: bool,
    pub new_group: bool,
}

impl Lists {
    pub fn item<'a>(&mut self, spec: &'a str) -> Result<Item<'a>, &'static str> {
        let (depth, mark) = spec.split_once(' ').ok_or("invalid list item")?;
        let decimal = |s: &str| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit());
        if !decimal(depth) {
            return Err("invalid list depth");
        }
        let depth = depth.parse::<usize>().map_err(|_| "invalid list depth")?;
        if depth > self.kinds.len() {
            return Err("list item skips a nesting level");
        }
        let number = match mark {
            "-" => None,
            n if decimal(n) => Some(n),
            _ => return Err("invalid list marker"),
        };
        let child = depth != 0 && depth == self.kinds.len();
        let new_group = self.kinds.get(depth) != Some(&number.is_some());
        self.kinds.truncate(depth);
        self.kinds.push(number.is_some());
        Ok(Item {
            depth,
            number,
            child,
            new_group,
        })
    }

    pub fn end(&mut self) -> Result<(), &'static str> {
        if self.kinds.is_empty() {
            return Err("list-end outside list");
        }
        self.kinds.clear();
        Ok(())
    }
}

impl Item<'_> {
    pub fn label(&self) -> String {
        match self.number {
            Some(n) => format!("{n}."),
            None => ["•", "◦", "■"][self.depth % 3].into(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::Scene;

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
