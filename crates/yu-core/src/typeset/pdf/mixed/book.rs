//! Page policy for the mixed renderer. The line breaker uses full
//! width before the column marker and one column afterwards. Only painting and destinations use the parity.
use super::{Error, Settings};

#[derive(Clone, Copy)]
pub struct Columns {
    pub start: usize,
    pub gutter: f32,
    pub before: u32,
}

pub struct Book {
    pub columns: Option<Columns>,
    /// margin_x is the binding margin and margin_y is the top margin.
    pub settings: Settings,
    pub outside: f32,
    pub bottom: f32,
    pub first: u32,
    pub verso: Head,
    pub recto: Head,
    pub position: Folio,
    pub prefix: String,
    pub suffix: String,
    pub hide_first_head: bool,
    pub hide_first_folio: bool,
}

pub enum Head {
    Off,
    Fixed(String),
    Chapter,
    Section,
}

#[derive(Clone, Copy)]
pub enum Folio {
    Left,
    Center,
    Right,
    Inside,
    Outside,
}

pub enum Heading {
    Chapter(String),
    Section(String),
}

impl Book {
    pub fn symmetric(settings: Settings) -> Self {
        let title = || {
            settings
                .running_title
                .clone()
                .map_or(Head::Off, Head::Fixed)
        };
        Self {
            columns: None,
            outside: settings.margin_x,
            bottom: settings.margin_y,
            first: 1,
            verso: title(),
            recto: title(),
            settings,
            position: Folio::Right,
            prefix: String::new(),
            suffix: String::new(),
            hide_first_head: false,
            hide_first_folio: false,
        }
    }

    pub(super) fn width(&self) -> f64 {
        f64::from(self.settings.width) - f64::from(self.settings.margin_x) - f64::from(self.outside)
    }

    pub(super) fn height(&self) -> f32 {
        self.settings.height - (self.settings.margin_y + self.bottom)
    }

    pub(super) fn validate(&self) -> Result<(), Error> {
        if !self.outside.is_finite()
            || self.outside < 0.
            || !self.bottom.is_finite()
            || self.bottom < 0.
            || self.height() <= 0.
            || self.width() <= 0.
        {
            return Err(Error::Geometry);
        }
        Ok(())
    }

    pub(super) fn number(&self, index: usize) -> u64 {
        u64::from(self.first) + index as u64
    }

    pub(super) fn left(&self, index: usize) -> f32 {
        if self.number(index) % 2 == 1 {
            self.settings.margin_x
        } else {
            self.outside
        }
    }

    pub(super) fn head(&self, index: usize) -> &Head {
        if index == 0 && self.hide_first_head {
            &Head::Off
        } else if self.number(index) % 2 == 1 {
            &self.recto
        } else {
            &self.verso
        }
    }

    pub(super) fn folio(&self, index: usize) -> Option<(String, f32)> {
        if !self.settings.folios || (index == 0 && self.hide_first_folio) {
            return None;
        }
        let n = self.number(index);
        let align = match self.position {
            Folio::Left => 0.,
            Folio::Center => 0.5,
            Folio::Right => 1.,
            Folio::Outside => (n % 2) as f32,
            Folio::Inside => 1. - (n % 2) as f32,
        };
        Some((format!("{}{n}{}", self.prefix, self.suffix), align))
    }
}

#[derive(Default, Clone, Copy)]
pub(super) struct Titles<'a> {
    chapter: Option<&'a str>,
    section: Option<&'a str>,
}

impl<'a> Titles<'a> {
    /// Show the first chapter on this page and its first section. Carry
    /// the final pair to the next page, even on a page without a header.
    pub fn advance(&mut self, marks: impl Iterator<Item = &'a Heading>) -> Self {
        let mut shown = *self;
        let mut chapters = 0;
        let mut section_seen = false;
        for mark in marks {
            match mark {
                Heading::Chapter(text) => {
                    chapters += 1;
                    self.chapter = Some(text);
                    self.section = None;
                    if chapters == 1 {
                        shown = *self;
                        section_seen = false;
                    }
                }
                Heading::Section(text) => {
                    self.section = Some(text);
                    if chapters <= 1 && !section_seen {
                        shown.section = Some(text);
                        section_seen = true;
                    }
                }
            }
        }
        shown
    }

    pub fn pick(&self, head: &'a Head) -> Option<&'a str> {
        match head {
            Head::Off => None,
            Head::Fixed(text) => Some(text),
            Head::Chapter => self.chapter,
            Head::Section => self.section,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn page_numbers_determine_both_binding_and_folio_alignment() {
        let mut book = Book::symmetric(Settings::default());
        book.first = 2;
        book.outside = 32.;
        assert_eq!((book.left(0), book.left(1)), (32., 48.));
        for (pos, even, odd) in [
            (Folio::Left, 0., 0.),
            (Folio::Right, 1., 1.),
            (Folio::Center, 0.5, 0.5),
            (Folio::Outside, 0., 1.),
            (Folio::Inside, 1., 0.),
        ] {
            book.position = pos;
            assert_eq!(book.folio(0), Some(("2".into(), even)));
            assert_eq!(book.folio(1), Some(("3".into(), odd)));
        }
        book.verso = Head::Chapter;
        book.hide_first_head = true;
        assert!(matches!(book.head(0), Head::Off));
        assert!(book.folio(0).is_some());
        book.hide_first_head = false;
        book.hide_first_folio = true;
        assert!(matches!(book.head(0), Head::Chapter));
        assert_eq!(book.folio(0), None);
        assert_eq!(book.folio(1), Some(("3".into(), 0.)));
    }

    #[test]
    fn the_running_pair_stays_in_one_chapter_and_the_last_pair_carries() {
        let marks = [
            Heading::Chapter("A".into()),
            Heading::Section("one".into()),
            Heading::Section("two".into()),
            Heading::Chapter("B".into()),
            Heading::Section("three".into()),
        ];
        let mut state = Titles::default();
        let shown = state.advance(marks.iter());
        assert_eq!(shown.pick(&Head::Chapter), Some("A"));
        assert_eq!(shown.pick(&Head::Section), Some("one"));
        let next = state.advance(std::iter::empty());
        assert_eq!(next.pick(&Head::Chapter), Some("B"));
        assert_eq!(next.pick(&Head::Section), Some("three"));
        let reset = state.advance(marks[..1].iter());
        assert_eq!(reset.pick(&Head::Section), None);
    }
}
