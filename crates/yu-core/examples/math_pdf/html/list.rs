use super::super::scene::list::{Item, Lists};
use std::fmt::Write;

#[derive(Default)]
pub(super) struct Tree {
    levels: Lists,
    // Every open list owns its current li. A nested list starts before
    // that li closes. Its last sibling closes on dedent or list-end.
    tags: Vec<&'static str>,
}

impl Tree {
    pub fn item(&mut self, out: &mut String, value: &str) -> Result<(), &'static str> {
        let item = self.levels.item(value)?;
        if item.new_group {
            self.close_to(out, item.depth);
            self.tags.push(open(out, &item));
        } else {
            self.close_to(out, item.depth + 1);
            out.push_str("</li>\n");
        }
        // Markers are fixed symbols or checked ASCII decimal digits.
        write!(out, "<li data-marker='{}'>", item.label()).unwrap();
        Ok(())
    }

    pub fn end(&mut self, out: &mut String) -> Result<(), &'static str> {
        self.levels.end()?;
        self.close_to(out, 0);
        Ok(())
    }

    pub fn active(&self) -> bool {
        !self.tags.is_empty()
    }

    fn close_to(&mut self, out: &mut String, depth: usize) {
        while self.tags.len() > depth {
            let tag = self.tags.pop().unwrap();
            writeln!(out, "</li></{tag}>").unwrap();
        }
    }
}

fn open(out: &mut String, item: &Item<'_>) -> &'static str {
    if let Some(n) = &item.number {
        write!(out, "<ol start='{n}'>").unwrap();
        "ol"
    } else {
        out.push_str("<ul>");
        "ul"
    }
}
