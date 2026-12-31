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

/// The importer collects user roles at band roots. A private root reaches
/// its lexical children, but never a bundled default reading on their behalf.
pub(super) enum RoleAccess {
    Members(Access),
    PrivateBand(usize),
    // Unlinked single-file programs have no band entry; library code has
    // none either, so use syntax-root identity rather than comparing None.
    PrivateSource(Node),
}

impl RoleAccess {
    pub fn at(header: &Node, bands: &Bands) -> Self {
        if !tokens(header).any(|t| t.kind() == K::MyKw) {
            return Self::Members(Access::declared(header, bands));
        }
        match bands.of(header) {
            Some(owner) => Self::PrivateBand(owner),
            None => {
                Self::PrivateSource(header.ancestors().last().unwrap_or_else(|| header.clone()))
            }
        }
    }

    pub fn reaches(&self, site: &Node, bands: &Bands) -> bool {
        match self {
            Self::Members(access) => access.reaches(site, bands),
            Self::PrivateBand(owner) => bands.of(site) == Some(*owner),
            Self::PrivateSource(root) => site.ancestors().last().as_ref() == Some(root),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn private_role_excludes_library_reader_even_without_a_band_table() {
        let lib = super::super::Prelude::standard().unwrap();
        let reader = lib.parse("say 0\n".into()).unwrap();
        let child_file = lib.parse("say 1\n".into()).unwrap();
        for (keyword, library_access) in [("my", false), ("our", true)] {
            let root = lib
                .parse(format!("{keyword} role local 'a:\n    pub a.readout: int\n").into())
                .unwrap();
            let header = root
                .children()
                .find(|n| n.kind() == K::RoleDeclaration)
                .unwrap();
            let bands = Bands::default();
            let access = RoleAccess::at(&header, &bands);
            assert!(access.reaches(&header, &bands));
            assert_eq!(access.reaches(&reader, &bands), library_access);
            let mut linked = Bands::default();
            linked.insert(root.clone(), 0);
            linked.insert(child_file.clone(), 0);
            let access = RoleAccess::at(&header, &linked);
            assert!(access.reaches(&child_file, &linked));
            assert_eq!(access.reaches(&reader, &linked), library_access);
        }
    }
}
