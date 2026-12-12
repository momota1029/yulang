//! Persistent lists of lexical bindings and immutable window descriptors.
//! A copied scope is two shared heads, independent of the lexical depth.

use std::rc::Rc;

pub(super) struct Chain<T>(Option<Rc<(T, Self)>>);

impl<T> Default for Chain<T> {
    fn default() -> Self {
        Self(None)
    }
}

impl<T> Clone for Chain<T> {
    fn clone(&self) -> Self {
        Self(self.0.clone())
    }
}

impl<T> Chain<T> {
    pub fn cons(&self, head: T) -> Self {
        Self(Some(Rc::new((head, self.clone()))))
    }

    pub fn uncons(&self) -> Option<(&T, Self)> {
        self.0.as_deref().map(|(item, tail)| (item, tail.clone()))
    }

    pub fn iter(&self) -> impl Iterator<Item = &T> {
        std::iter::successors(self.0.as_deref(), |(_, tail)| tail.0.as_deref())
            .map(|(item, _)| item)
    }
}

impl<T> Drop for Chain<T> {
    fn drop(&mut self) {
        // Releasing a long unshared tail must not recurse on the host stack.
        while let Some(head) = self.0.take() {
            let Ok((_, mut tail)) = Rc::try_unwrap(head) else {
                break;
            };
            self.0 = tail.0.take();
        }
    }
}
