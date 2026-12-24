//! A structural list stores values (including protected closures) with
//! their original representations. Pattern tails share the backing array.
use super::*;

#[derive(Clone)]
pub(in super::super) struct Items {
    storage: Rc<[Data]>,
    range: std::ops::Range<usize>,
    owner: Option<TreeFamily>,
}

impl std::ops::Deref for Items {
    type Target = [Data];

    fn deref(&self) -> &[Data] {
        &self.storage[self.range.clone()]
    }
}

impl Items {
    pub(super) fn new(values: Vec<Data>, owner: Option<TreeFamily>) -> Self {
        Self {
            range: 0..values.len(),
            storage: values.into(),
            owner,
        }
    }

    pub(in super::super) fn owner(&self) -> Option<TreeFamily> {
        self.owner
    }

    pub(super) fn trim(&self, front: usize, back: usize) -> Self {
        debug_assert!(front + back <= self.len());
        Self {
            range: self.range.start + front..self.range.end - back,
            ..self.clone()
        }
    }

    pub(in super::super) fn join(
        &self,
        other: &Self,
        values: Vec<Data>,
        site: &Node,
    ) -> Check<Data> {
        let owner = match (self.owner, other.owner) {
            (Some(a), Some(b)) if a != b => return Err(mismatch(site)),
            (a, b) if a == b => a,
            _ => None,
        };
        Ok(Data::List(Self::new(values, owner)))
    }

    pub(in super::super) fn rebuild(&self, values: Vec<Data>) -> Self {
        Self::new(values, self.owner)
    }
}

impl Data {
    pub(in super::super) fn elements(&self) -> &[Data] {
        match self {
            Data::List(xs) => xs,
            Data::Tuple(xs) => xs,
            Data::Constructor(_, xs) => xs,
            _ => unreachable!("positional product"),
        }
    }

    pub(in super::super) fn elements_mut(&mut self) -> &mut [Data] {
        match self {
            Data::List(xs) => {
                if xs.len() != xs.storage.len() && Rc::strong_count(&xs.storage) > 1 {
                    *xs = xs.rebuild(xs.to_vec());
                }
                &mut Rc::make_mut(&mut xs.storage)[xs.range.clone()]
            }
            Data::Tuple(xs) => Rc::make_mut(xs),
            Data::Constructor(_, xs) => Rc::make_mut(xs).as_mut_slice(),
            _ => unreachable!("positional product"),
        }
    }
}

impl Driver<'_> {
    // StoredLists.sound. Inspect only the owner. Opening fields here
    // would risk changing the visibility of a stored callback.
    pub(in super::super) fn demand_enum_list(
        &self,
        arg: Data,
        owner: usize,
        site: &Node,
    ) -> Check<Data> {
        self.demand_family_list(arg, TreeFamily::Enum(owner), site)
    }

    pub(in super::super) fn demand_family_list(
        &self,
        arg: Data,
        owner: TreeFamily,
        site: &Node,
    ) -> Check<Data> {
        match arg {
            Data::Packed(xs) if xs.owner == owner => return Ok(Data::Packed(xs)),
            Data::List(mut xs) => {
                let valid = match xs.owner {
                    Some(other) => other == owner,
                    None => xs.iter().all(|v| {
                        matches!(v, Data::Never(_))
                            || match owner {
                                TreeFamily::Enum(id) => self.all_tags(
                                    v,
                                    |tag| matches!(tag, Tag::Enum(k) if k.owner == id),
                                ),
                                TreeFamily::Struct(id) => self.tree_record_id(v) == Some(id),
                            }
                    }),
                };
                if valid {
                    xs.owner = Some(owner);
                    return Ok(Data::List(xs));
                }
            }
            Data::Sequence(i) if self.general_empty(i) => {
                return Ok(Data::List(Items::new(Vec::new(), Some(owner))));
            }
            _ => (),
        }
        Err(mismatch(site))
    }
}
