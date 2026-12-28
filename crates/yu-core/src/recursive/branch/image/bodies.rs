//! An ordinary compile or load owns its bodies. Incremental compilation
//! can retain individual bodies across edits. Both layouts serialize as
//! the same ordered sequence, with no storage tag in the portable image.
use super::Body;
use serde::{Deserialize, Serialize};
use std::{fmt, ops::Index, sync::Arc};

#[derive(Serialize, Deserialize)]
#[serde(untagged, from = "Vec<Body>")]
pub(in super::super) enum BodyTable {
    Owned(Vec<Body>),
    Shared(Vec<Arc<Body>>),
}

impl BodyTable {
    pub fn len(&self) -> usize {
        match self {
            Self::Owned(bodies) => bodies.len(),
            Self::Shared(bodies) => bodies.len(),
        }
    }

    pub fn get(&self, index: usize) -> Option<&Body> {
        match self {
            Self::Owned(bodies) => bodies.get(index),
            Self::Shared(bodies) => bodies.get(index).map(Arc::as_ref),
        }
    }

    #[cfg(any(feature = "syntax", test))]
    pub fn get_mut(&mut self, index: usize) -> Option<&mut Body> {
        match self {
            Self::Owned(bodies) => bodies.get_mut(index),
            Self::Shared(bodies) => Arc::get_mut(bodies.get_mut(index)?),
        }
    }

    pub fn iter(&self) -> impl ExactSizeIterator<Item = &Body> {
        (0..self.len()).map(|i| &self[i])
    }
}

impl From<Vec<Body>> for BodyTable {
    fn from(bodies: Vec<Body>) -> Self {
        Self::Owned(bodies)
    }
}

impl From<Vec<Arc<Body>>> for BodyTable {
    fn from(bodies: Vec<Arc<Body>>) -> Self {
        Self::Shared(bodies)
    }
}

impl Index<usize> for BodyTable {
    type Output = Body;

    fn index(&self, i: usize) -> &Body {
        match self {
            Self::Owned(bodies) => &bodies[i],
            Self::Shared(bodies) => &bodies[i],
        }
    }
}

impl fmt::Debug for BodyTable {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_list().entries(self.iter()).finish()
    }
}

#[cfg(all(test, feature = "syntax"))]
mod tests {
    use super::*;
    use crate::recursive::branch::{
        Base, BodyCache, Expr, Function, Image, Instruction, LinkError, Links, Program, Value,
    };

    fn script(cache: Option<(&BodyCache, &mut BodyCache)>) -> Program {
        let entry = Function {
            bindings: vec![
                Expr::Literal(Value::Text("a".into())),
                Expr::Literal(Value::Text("b".into())),
                Expr::Read(1),
            ],
            body: Expr::Literal(Value::Bit(false)),
        };
        Program::prepare_script(vec![entry], Links::default(), cache)
            .unwrap()
            .link()
            .unwrap()
    }

    #[test]
    fn a_rejected_window_never_changes_the_earlier_inputs() {
        let mut program = script(None);
        let original = serde_json::to_vec(program.image()).unwrap();
        let replacements: [Arc<str>; 2] = ["x".into(), "y".into()];
        assert!(!program.rebind_text(1, &replacements)); // Ends in a capture.
        assert!(!program.rebind_text(2, &replacements)); // Past the image.
        assert!(!program.rebind_text(usize::MAX, &[]));
        assert!(program.rebind_text(3, &[]));
        assert_eq!(serde_json::to_vec(program.image()).unwrap(), original);

        let loaded: Image = serde_json::from_slice(&original).unwrap();
        assert!(matches!(loaded.bodies, BodyTable::Owned(_)));
        let mut restored = script(None);
        restored.executable = loaded.link().unwrap();
        let mut shared = script(Some((&BodyCache::default(), &mut BodyCache::default())));
        assert_eq!(serde_json::to_vec(shared.image()).unwrap(), original);
        let BodyTable::Shared(bodies) = &shared.image().bodies else {
            panic!("incremental build did not use shared storage")
        };
        let held = bodies[2].clone();
        assert!(!shared.rebind_text(0, &replacements));
        assert_eq!(serde_json::to_vec(shared.image()).unwrap(), original);
        drop(held);
        assert!(shared.rebind_text(0, &replacements));
        assert!(restored.rebind_text(0, &replacements));
        assert!(program.rebind_text(0, &replacements));
        let updated = serde_json::to_vec(program.image()).unwrap();
        assert_ne!(updated, original);
        assert_eq!(serde_json::to_vec(shared.image()).unwrap(), updated);
        assert_eq!(serde_json::to_vec(restored.image()).unwrap(), updated);
        for (i, text) in replacements.iter().enumerate() {
            assert!(matches!(&program.image().bodies[1 + i].code[0],
                Instruction::Push(Value::Text(actual)) if actual == text));
        }
    }

    #[test]
    fn loading_keeps_the_public_boundary_and_rejects_corrupt_captures() {
        let program = script(None);
        assert!(matches!(program.image().bodies, BodyTable::Owned(_)));
        let bytes = serde_json::to_vec(program.image()).unwrap();
        let mut image: Image = serde_json::from_slice(&bytes).unwrap();
        assert_eq!(serde_json::to_vec(&image).unwrap(), bytes);
        for value in [program.image(), &image] {
            assert!(value.public_body(0).is_some());
            assert!(value.public_body(1).is_none());
            assert!(value.public_body(usize::MAX).is_none());
        }
        assert_eq!(program.executable.run(1, Value::Bit(false), 1), None);
        image.bodies.get_mut(2).unwrap().code[0] = Instruction::Capture(1);
        assert_eq!(
            image.link().unwrap_err(),
            LinkError {
                function: 2,
                input: Base::Bool
            }
        );
    }
}
