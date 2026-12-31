//! Keep the three ground string dictionaries for one traversal. All
//! lookups are lazy, so an absent, unused renderer is never required.
use super::*;
use attached::TextMember;
use std::cell::OnceCell;

type Member = OnceCell<Option<Rc<TextMember>>>;

pub(super) struct Format {
    pub value: Data,
    inline: Member,
    block: Member,
    join: Member,
}

impl Format {
    pub fn new(value: Data) -> Self {
        Self {
            value,
            inline: Member::new(),
            block: Member::new(),
            join: Member::new(),
        }
    }

    pub fn owner(&self) -> Option<&str> {
        match &self.value {
            Data::Record(Some(owner), _) => Some(owner),
            _ => None,
        }
    }

    pub fn text(&self, d: &Driver<'_>, method: &str, site: &Node) -> Option<&TextMember> {
        let slot = match method {
            "render_inline" => &self.inline,
            "render_block" => &self.block,
            _ => return None,
        };
        slot.get_or_init(|| d.attached.closed_text(d, self.owner()?, method, site))
            .as_deref()
    }

    pub fn join(&self, d: &Driver<'_>, site: &Node) -> Option<&TextMember> {
        self.join
            .get_or_init(|| d.attached.closed_join(d, self.owner()?, site))
            .as_deref()
    }
}
