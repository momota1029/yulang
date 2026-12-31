//! §2.2. `our` on a member reaches every file of its band and no other.
//! A program and each band it opens have a root scope of their own; the
//! bundled library is one band, which this table leaves out.
use super::{K, Node, tokens};
use std::rc::Rc;

/// The band of each source file, by the root of its syntax tree.
#[derive(Clone, Debug, Default)]
pub(super) struct Bands(Rc<rustc_hash::FxHashMap<Node, usize>>);

impl Bands {
    pub fn insert(&mut self, root: Node, band: usize) {
        Rc::make_mut(&mut self.0).insert(root, band);
    }

    pub fn of(&self, site: &Node) -> Option<usize> {
        if self.0.is_empty() {
            return None;
        }
        self.0.get(&site.ancestors().last()?).copied()
    }

    fn single(&self) -> bool {
        let mut bands = self.0.values();
        bands
            .next()
            .is_none_or(|first| bands.all(|band| band == first))
    }
}

/// Where a declared member can be selected.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) enum Access {
    #[default]
    Open,
    // None is the bundled library.
    Band(Option<usize>),
}

impl Access {
    /// The reach of the member that `header` declares.
    pub fn declared(header: &Node, bands: &Bands) -> Self {
        if tokens(header).any(|t| t.kind() == K::PubKw) {
            return Self::Open;
        }
        match bands.of(header) {
            // Only the library could read it from outside.
            Some(_) if bands.single() => Self::Open,
            band => Self::Band(band),
        }
    }

    /// A default of the library runs on behalf of its caller, so library
    /// source can select the members of every program.
    pub fn reaches(self, site: &Node, bands: &Bands) -> bool {
        match self {
            Self::Open => true,
            Self::Band(owner) => bands.of(site).is_none_or(|reader| owner == Some(reader)),
        }
    }
}
