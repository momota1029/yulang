//! Special cases in the same-build standard library image. Every other
//! scheme field carries its solved value, including declaration IDs and
//! the source ranges of outstanding type demands.
use super::Nominal;
use serde::{Deserialize, Deserializer};

/// An opaque constructor always names a static standard declaration.
/// Reject an unknown spelling instead of interning data from the image.
pub(super) fn opaque<'de, D: Deserializer<'de>>(d: D) -> Result<&'static str, D::Error> {
    let name = <&str>::deserialize(d)?;
    Nominal::opaque_name(name).ok_or_else(|| serde::de::Error::custom("unknown opaque constructor"))
}

// Driver-local values cannot be attached to a different read of the
// same declaration. Refuse the entire save if any are observed.
pub(super) mod absent {
    use serde::{Deserialize, Deserializer, Serializer};

    pub fn serialize<T, S: Serializer>(value: &Option<T>, s: S) -> Result<S::Ok, S::Error> {
        if value.is_some() {
            return Err(serde::ser::Error::custom("driver-local scheme"));
        }
        s.serialize_none()
    }

    pub fn deserialize<'de, T, D: Deserializer<'de>>(d: D) -> Result<Option<T>, D::Error> {
        match Option::<()>::deserialize(d)? {
            None => Ok(None),
            Some(()) => Err(serde::de::Error::custom("driver-local scheme")),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::*;

    fn inferred(source: &str) -> Scheme {
        let image = Prelude::standard()
            .unwrap()
            .compile_script(source.into())
            .unwrap();
        let scheme = image.schemes()[0].1.clone();
        drop(image);
        let mut s = Arc::try_unwrap(scheme).unwrap();
        // Dispatch links need the complete graph of callees. These tests
        // isolate type and diagnostic evidence from that outer graph.
        s.dispatch = None;
        s.forwarding = None;
        s
    }

    #[test]
    fn solved_signatures_keep_their_type_and_obligations() {
        for source in [
            "pub f x = [x, x+1]",
            "pub f x = x/2",
            "use std::list::*\npub f x = x[0]",
            "pub f (xs:list (int,int)) = xs",
            "struct point {x:float,y:float}\npub f (p:point) = (p.x,p)",
            "pub f g x = g x",
            "pub f x = {value:x, twice:(x,x)}",
        ] {
            let before = inferred(source);
            let bytes = postcard::to_stdvec(&before).unwrap();
            let after: Scheme = postcard::from_bytes(&bytes).unwrap();
            assert_eq!(before.to_string(), after.to_string(), "{source}");
            assert_eq!(
                format!("{:?}", before.arithmetic),
                format!("{:?}", after.arithmetic),
                "{source}"
            );
            assert_eq!(
                format!("{:?}", before.elements),
                format!("{:?}", after.elements),
                "{source}"
            );
            assert_eq!(
                format!("{:?}", before.demands),
                format!("{:?}", after.demands),
                "{source}"
            );
        }
    }

    #[test]
    fn a_source_free_annotation_keeps_its_range_and_type() {
        let mut s = inferred("pub f (x:int) = x");
        s.collector_report = Some("observer".into());
        let bytes = postcard::to_stdvec(&s).unwrap();
        let restored: Scheme = postcard::from_bytes(&bytes).unwrap();
        assert!(restored.collector_report.is_none());
        let (id, site) = &restored.demands[0];
        assert_eq!(s.demands[0].0, *id);
        assert_eq!(
            site.annotation(None),
            Some((Bound::scalar(Base::Int), 9..12))
        );
        s.stored = Some(0);
        assert!(postcard::to_stdvec(&s).is_err());
    }

    #[test]
    fn a_file_revision_cannot_lose_its_source_witness() {
        use crate::effect::nominal::syntax::SourceFile;
        let file = SourceFile(Arc::new(("other.yu".into(), "int".into())));
        let site = graph::DemandSite::from_annotation(Some(&file), Bound::scalar(Base::Int), 0..3)
            .unwrap();
        assert!(postcard::to_stdvec(&site).is_err());
    }

    #[test]
    fn solved_and_open_product_layouts_stay_distinct() {
        let open = ProductLayout::Open(Rc::new(ItemCenter::Fixed(lists::RowShape::Leaf)));
        let solved = ProductLayout::Solved(Rc::new(ItemCenter::Fixed(Bound::scalar(Base::Int))));
        for layout in [open, solved] {
            let before = AnyPosition::ProductFields {
                layout,
                paths: Rc::new([AnyPath {
                    keys: vec![(Field::Name("data".into()), true), (Field::Index(0), false)],
                    position: AnyPosition::Item,
                }]),
            };
            let bytes = postcard::to_stdvec(&before).unwrap();
            let after: AnyPosition = postcard::from_bytes(&bytes).unwrap();
            assert!(before == after);
        }
    }

    #[test]
    fn opaque_heads_can_only_refer_to_standard_declarations() {
        let save = |name| postcard::to_stdvec(&Nominal::Opaque(name)).unwrap();
        for name in [
            text::CHAR,
            text::BYTES,
            text::LINES,
            text::PATH,
            text::REF_LINES,
        ] {
            let restored: Nominal = postcard::from_bytes(&save(name)).unwrap();
            assert_eq!(restored, Nominal::Opaque(name));
        }
        assert!(postcard::from_bytes::<Nominal>(&save("foreign")).is_err());
    }
}
