//! A constructor's fresh positional arguments need only one owner.
//! Tuple payloads that already have an identity keep their original Rc.
use super::*;
use arrayvec::ArrayVec;

// Keep temporary constructor operands inline up to the largest node.
// Longer argument lists transfer their buffer to the ordinary tuple.
pub(in super::super) type TagFields = smallvec::SmallVec<[V; 6]>;

#[derive(Clone)]
pub(in super::super) struct Node<const N: usize> {
    pub tag: Arc<Tag>,
    pub fields: ArrayVec<V, N>,
}

impl V {
    pub fn tag_tuple(fields: TagFields) -> Self {
        if fields.spilled() {
            Self::tuple(fields.into_vec())
        } else {
            Self::components(fields.into_iter().collect())
        }
    }

    pub fn tagged_fields(tag: Arc<Tag>, fields: TagFields) -> Self {
        if (2..=6).contains(&fields.len())
            && !fields.iter().any(V::mobile)
            && tag.named.is_empty()
            && tag.error.is_none()
        {
            if fields.len() <= 3 {
                return Self::Node(Rc::new(Node {
                    tag,
                    fields: fields.into_iter().collect(),
                }));
            }
            return Self::WideNode(Rc::new(Node {
                tag,
                fields: fields.into_iter().collect(),
            }));
        }
        Self::tagged(tag, Some(Self::tag_tuple(fields)))
    }

    // The private AVL layout has six plain fields. Construct directly
    // from an array so there is no intermediate spilled SmallVec.
    pub fn tagged_six(tag: Arc<Tag>, fields: [V; 6]) -> Self {
        if fields.iter().any(V::mobile) || !tag.named.is_empty() || tag.error.is_some() {
            return Self::tagged(tag, Some(Self::tuple(fields.into())));
        }
        Self::WideNode(Rc::new(Node {
            tag,
            fields: fields.into(),
        }))
    }

    #[inline]
    pub fn node_parts(&self) -> Option<(&Arc<Tag>, &[V])> {
        match self {
            Self::Node(n) => Some((&n.tag, &n.fields)),
            Self::WideNode(n) => Some((&n.tag, &n.fields)),
            _ => None,
        }
    }

    #[inline]
    pub fn variant_tag(&self) -> Option<&Arc<Tag>> {
        match self {
            Self::Variant(v, _) => Some(&v.0),
            Self::Node(n) => Some(&n.tag),
            Self::WideNode(n) => Some(&n.tag),
            _ => None,
        }
    }

    #[inline]
    pub fn plain_fields(&self) -> Option<(&Arc<Tag>, &[V])> {
        if let Self::Variant(v, false) = self {
            let Self::Tuple(fields, false) = v.1.as_ref()? else {
                return None;
            };
            Some((&v.0, fields))
        } else {
            self.node_parts()
        }
    }

    // Detach weak projection handles too. A boxed pair has two
    // distinct ownership boundaries, even if its outer Rc is unique.
    #[inline]
    pub fn edit_fields(&mut self) -> Option<(&mut Arc<Tag>, &mut [V])> {
        match self {
            Self::Node(n) => {
                let n = Rc::make_mut(n);
                Some((&mut n.tag, &mut n.fields))
            }
            Self::WideNode(n) => {
                let n = Rc::make_mut(n);
                Some((&mut n.tag, &mut n.fields))
            }
            Self::Variant(v, false) => {
                let (tag, payload) = Rc::make_mut(v);
                let Self::Tuple(fields, false) = payload.as_mut()? else {
                    return None;
                };
                Some((tag, Rc::make_mut(fields).as_mut_slice()))
            }
            _ => None,
        }
    }

    // Only an escaping payload needs a first-class tuple.
    pub fn variant_payload(&self) -> Option<V> {
        match self {
            Self::Variant(v, _) => v.1.clone(),
            _ => Some(Self::Tuple(
                Rc::new(self.node_parts()?.1.iter().cloned().collect()),
                false,
            )),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn tag(n: usize) -> Arc<Tag> {
        Arc::new(Tag {
            comparison: None,
            named: Box::default(),
            error: None,
            name: "product".into(),
            grants: vec![None; n].into_boxed_slice(),
        })
    }

    fn show(v: &V) -> String {
        let mut result = String::new();
        v.show(&mut result).unwrap();
        result
    }

    #[test]
    fn both_representations_compare_and_render_alike_inside_a_unary_constructor() {
        assert!(size_of::<V>() <= 16);
        for n in 2..=7 {
            let t = tag(n);
            let mut fields: TagFields = (0..n as i64).map(V::Small).collect();
            fields[1] = V::tagged(tag(1), Some(V::Small(42)));
            let boxed = V::tagged(t.clone(), Some(V::tag_tuple(fields.clone())));
            let packed = V::tagged_fields(t, fields);
            assert_eq!(packed.node_parts().is_some(), n <= 6);
            for (a, b) in [(&boxed, &packed), (&packed, &boxed)] {
                assert!(
                    binary(Arithmetic::Eq, a.clone(), b.clone())
                        .unwrap()
                        .bit()
                        .unwrap()
                );
                assert_eq!(show(a), show(b));
                assert_eq!(
                    show(&V::tagged(tag(1), Some(a.clone()))),
                    show(&V::tagged(tag(1), Some(b.clone())))
                );
            }
        }
    }

    #[test]
    fn roots_and_escaped_products_remain_snapshots_after_an_edit() {
        for n in [2, 3, 4, 6, 7] {
            let mut v = V::tagged_fields(tag(n), (0..n as i64).map(V::Small).collect());
            let before = v.clone();
            let payload = v.variant_payload().unwrap();
            v.edit_fields().unwrap().1[0] = V::Small(42);
            assert!(
                !binary(Arithmetic::Eq, before.clone(), v.clone())
                    .unwrap()
                    .bit()
                    .unwrap()
            );
            assert!(matches!(before.plain_fields().unwrap().1[0], V::Small(0)));
            drop(before);
            v.edit_fields().unwrap().1[1] = V::Small(43);
            assert!(matches!(payload.at(0), Ok(V::Small(0))));
            assert!(matches!(payload.at(1), Ok(V::Small(1))));
        }
    }

    #[test]
    fn functions_and_error_values_keep_their_ordinary_transport() {
        let mut fields = [const { V::Unit }; 6];
        fields[5] = V::Function(0);
        let v = V::tagged_six(tag(6), fields);
        assert!(matches!(v, V::Variant(_, true)));
        let v = V::tagged_fields(tag(2), smallvec::smallvec![V::Unit, v]);
        assert!(matches!(v, V::Variant(_, true)));
        let mut t = tag(2);
        Arc::get_mut(&mut t).unwrap().error = Some(0);
        let error = V::tagged_fields(t, smallvec::smallvec![V::Small(1), V::Small(2)]);
        assert!(matches!(error, V::Variant(_, false)));
    }
}
