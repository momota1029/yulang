//! Automatic page slots only grow. Deferred text can grow or shrink.
//! Both kinds share the same page snapshot and paragraph reflow.
use super::{
    Error, Extent, Paragraph, Point, ReservationKind, Shaper, japanese::Folios, runs::Shaped,
};

pub(super) struct Entry {
    pub index: usize,
    widths: Option<Vec<Extent>>,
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
        folios: &Folios<'_>,
        destinations: &[Option<(usize, Point)>],
    ) -> Result<bool, Error> {
        for (i, reservation) in p.slots.iter().enumerate() {
            let ReservationKind::Page {
                target,
                automatic: true,
                ..
            } = reservation.kind
            else {
                continue;
            };
            let face = p.runs[reservation.run].face;
            let (page, _) = destinations
                .get(target)
                .copied()
                .flatten()
                .ok_or(Error::Geometry)?;
            let number = folios.label(page);
            let (_, used) = shapers[face].label(&number)?;
            if used > shaped.reserved[i].width {
                self.widths.get_or_insert_with(|| shaped.reserved.clone())[i].width = used;
            }
        }
        Ok(self.changed())
    }

    pub fn changed(&self) -> bool {
        self.widths.is_some()
    }

    pub fn resize(&mut self, shaped: &Shaped, i: usize, extent: Extent) {
        self.widths.get_or_insert_with(|| shaped.reserved.clone())[i] = extent;
    }

    pub fn take_widths(&mut self) -> Vec<Extent> {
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
