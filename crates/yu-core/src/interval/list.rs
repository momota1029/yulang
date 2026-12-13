//! Unary list builders and computed list bindings (§4.7, §6.5).
//! See Fresh.Interval.UnionFlow.OpenFlow.Builder.function and computed.
//! T is a resolved type identity. Only the caller decides which casts
//! are available at a particular construction site.
#[cfg(feature = "syntax")]
pub mod program;

use std::{collections::HashSet, hash::Hash, ops::Range};

#[derive(Debug)]
pub struct Builder<T> {
    list: Range<usize>,
    sites: Vec<Element<T>>,
    fixed: Vec<T>,
    copies: bool,
}

#[derive(Debug, PartialEq, Eq)]
pub struct Element<T> {
    pub site: Range<usize>,
    /// None refers to the function argument.
    pub source: Option<T>,
}

/// One instantiation of the empty tail, preserved by every cons.
/// A bare [] is generalized before this step (Fresh.Weak.Specializes).
#[derive(Debug)]
pub struct Binding<'a, T> {
    builder: &'a Builder<T>,
    center: usize,
    argument: &'a [T],
    target: Option<T>,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Error<E> {
    Conflict,
    Boundary { site: Range<usize>, cause: E },
}

#[derive(Debug, PartialEq, Eq)]
pub struct Plan<'a, T> {
    pub center: usize,
    pub constructor: Range<usize>,
    pub elements: &'a [Element<T>],
    pub argument: &'a [T],
    pub parameter: Parameter<'a, T>,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Parameter<'a, T> {
    Expected(T),
    Union(Vec<&'a T>),
}

impl<T: Eq + Hash + Clone> Builder<T> {
    pub fn new(list: Range<usize>, sites: Vec<Element<T>>) -> Self {
        let copies = sites.iter().any(|e| e.source.is_none());
        let fixed = unique(sites.iter().filter_map(|e| e.source.as_ref()))
            .into_iter()
            .cloned()
            .collect();
        Self {
            list,
            sites,
            fixed,
            copies,
        }
    }

    /// Public result uses the input variable exactly when this is true.
    pub fn copies(&self) -> bool {
        self.copies
    }

    pub fn fixed(&self) -> &[T] {
        &self.fixed
    }

    pub fn bind<'a>(&'a self, center: usize, argument: &'a [T]) -> Binding<'a, T> {
        Binding {
            builder: self,
            center,
            argument,
            target: None,
        }
    }
}

impl<'a, T: Eq + Hash> Binding<'a, T> {
    pub fn center(&self) -> usize {
        self.center
    }
    pub fn target(&self) -> Option<&T> {
        self.target.as_ref()
    }

    /// The lower bound before applying any deferred conversions.
    pub fn lower(&self) -> Vec<&'a T> {
        let arg = if self.builder.copies {
            self.argument
        } else {
            &[]
        };
        unique(arg.iter().chain(&self.builder.fixed))
    }

    /// A fixed target is shared by every use. Check every alternative
    /// of a union at its original site before installing the target.
    pub fn require<E>(
        &mut self,
        target: T,
        mut check: impl FnMut(&Range<usize>, &T, &T) -> Result<(), E>,
    ) -> Result<(), Error<E>> {
        if let Some(old) = &self.target {
            return if *old == target {
                Ok(())
            } else {
                Err(Error::Conflict)
            };
        }
        for e in &self.builder.sites {
            let sources = match &e.source {
                Some(t) => std::slice::from_ref(t),
                None => self.argument,
            };
            for src in sources {
                check(&e.site, src, &target).map_err(|cause| Error::Boundary {
                    site: e.site.clone(),
                    cause,
                })?;
            }
        }
        self.target = Some(target);
        Ok(())
    }

    /// Only finalize after all uses in the file have been checked.
    pub fn finish(self) -> Plan<'a, T> {
        let parameter = match self.target {
            Some(t) => Parameter::Expected(t),
            None => Parameter::Union(self.lower()),
        };
        Plan {
            center: self.center,
            constructor: self.builder.list.clone(),
            elements: &self.builder.sites,
            argument: self.argument,
            parameter,
        }
    }
}

fn unique<'a, T: Eq + Hash>(items: impl Iterator<Item = &'a T>) -> Vec<&'a T> {
    let mut seen = HashSet::new();
    items.filter(|t| seen.insert(*t)).collect()
}
