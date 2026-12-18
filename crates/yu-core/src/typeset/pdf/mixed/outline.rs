//! Only automatic page slots participate in reflow. Each retry strictly
//! increases at least one width to the measured advance of a possible
//! page number. A finite document has only finitely many such advances.
use super::{Book, Error, Paragraph, Point, Shaper, runs::Shaped};

pub(super) struct Entry {
    pub index: usize,
    widths: Option<Vec<u64>>,
    original: Option<Box<Shaped>>,
}

impl Entry {
    pub fn new(index: usize) -> Self {
        Self {
            index,
            widths: None,
            original: None,
        }
    }

    pub fn widen(
        &mut self,
        p: &Paragraph,
        shaped: &Shaped,
        shapers: &[Shaper<'_, '_>],
        book: &Book,
        destinations: &[Option<(usize, Point)>],
    ) -> Result<bool, Error> {
        for (i, reservation) in p.slots.iter().enumerate() {
            let Some(face) = reservation.auto_face else {
                continue;
            };
            let (page, _) = destinations
                .get(reservation.slot.target)
                .copied()
                .flatten()
                .ok_or(Error::Geometry)?;
            let number = book.number(page).to_string();
            let (_, used) = shapers[face].label(&number)?;
            if used > shaped.reserved[i] {
                self.widths.get_or_insert_with(|| shaped.reserved.clone())[i] = used;
            }
        }
        Ok(self.changed())
    }

    pub fn changed(&self) -> bool {
        self.widths.is_some()
    }

    pub fn take_widths(&mut self) -> Vec<u64> {
        self.widths.take().unwrap()
    }

    // LineCache holds the initial rows. Restore their matching glyphs
    // so an edit that needs less space agrees with a fresh build.
    pub fn replace(&mut self, shaped: &mut Shaped, next: Shaped, cached: bool) {
        let old = std::mem::replace(shaped, next);
        if cached && self.original.is_none() {
            self.original = Some(Box::new(old));
        }
    }

    pub fn restore(self, shaped: &mut [Shaped]) {
        if let Some(original) = self.original {
            shaped[self.index] = *original;
        }
    }
}
