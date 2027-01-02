//! Incremental compilation can retain individual bodies across edits.
//! Restored print images own a single instruction buffer. Every layout
//! exposes the same per-body slices and portable sequence of bodies.
use super::{Body, BodyRef};
use serde::{Deserialize, Serialize, Serializer};
use std::{fmt, sync::Arc};

#[derive(Deserialize)]
#[serde(from = "Vec<Body>")]
pub(in super::super) struct BodyTable {
    storage: Storage,
    #[cfg(feature = "syntax")]
    edited_binary: bool,
}

enum Storage {
    Owned(Vec<Body>),
    Shared(Vec<Arc<Body>>),
    #[cfg(all(feature = "syntax", feature = "pdf", not(target_family = "wasm")))]
    Packed(Box<super::tape::Packed>),
}

impl BodyTable {
    fn new(storage: Storage) -> Self {
        Self {
            storage,
            #[cfg(feature = "syntax")]
            edited_binary: false,
        }
    }

    #[cfg(all(feature = "syntax", feature = "pdf", not(target_family = "wasm")))]
    pub(super) fn packed(bodies: super::tape::Packed) -> Self {
        Self::new(Storage::Packed(Box::new(bodies)))
    }

    #[cfg(feature = "syntax")]
    pub fn shared(&self) -> Option<&[Arc<Body>]> {
        match &self.storage {
            Storage::Shared(bodies) => Some(bodies),
            _ => None,
        }
    }

    #[cfg(all(test, feature = "syntax"))]
    pub fn owned_mut(&mut self) -> Option<&mut [Body]> {
        match &mut self.storage {
            Storage::Owned(bodies) => {
                self.edited_binary = true;
                Some(bodies)
            }
            _ => None,
        }
    }

    #[cfg(feature = "syntax")]
    pub fn binary_literals_intact(&self) -> bool {
        !self.edited_binary
    }

    pub fn len(&self) -> usize {
        match &self.storage {
            Storage::Owned(bodies) => bodies.len(),
            Storage::Shared(bodies) => bodies.len(),
            #[cfg(all(feature = "syntax", feature = "pdf", not(target_family = "wasm")))]
            Storage::Packed(bodies) => bodies.len(),
        }
    }

    #[inline]
    pub fn get(&self, index: usize) -> Option<BodyRef<'_>> {
        match &self.storage {
            Storage::Owned(bodies) => Some(bodies.get(index)?.view()),
            Storage::Shared(bodies) => Some(bodies.get(index)?.view()),
            #[cfg(all(feature = "syntax", feature = "pdf", not(target_family = "wasm")))]
            Storage::Packed(bodies) => bodies.get(index),
        }
    }

    #[inline]
    pub fn at(&self, index: usize) -> BodyRef<'_> {
        self.get(index).expect("body index in range")
    }

    // Prepared steps belong to this image. Resolve a known offset once
    // against its packed row. A rebind can change the value, never its
    // position. Other tables keep their per-body offsets.
    #[cfg(feature = "syntax")]
    #[inline]
    pub fn position(&self, _index: usize, offset: u32) -> Option<u32> {
        match &self.storage {
            Storage::Owned(_) | Storage::Shared(_) => Some(offset),
            #[cfg(all(feature = "pdf", not(target_family = "wasm")))]
            Storage::Packed(bodies) => bodies.position(_index, offset),
        }
    }

    #[cfg(feature = "syntax")]
    #[inline]
    pub fn instruction(&self, index: usize, position: u32) -> Option<&super::Instruction> {
        match &self.storage {
            Storage::Owned(bodies) => bodies.get(index)?.code.get(position as usize),
            Storage::Shared(bodies) => bodies.get(index)?.code.get(position as usize),
            #[cfg(all(feature = "pdf", not(target_family = "wasm")))]
            Storage::Packed(bodies) => bodies.instruction(position),
        }
    }

    #[cfg(feature = "syntax")]
    pub(super) fn unique_text(&mut self, index: usize) -> bool {
        use super::super::{Instruction as I, Value};
        // Validate without exposing a mutable binary on a failed rebind.
        matches!(
            self.storage.code_mut(index),
            Some([I::Push(Value::Text(_)), I::Return])
        )
    }

    #[cfg(feature = "syntax")]
    pub fn code_mut(&mut self, index: usize) -> Option<&mut [super::Instruction]> {
        let code = self.storage.code_mut(index)?;
        // A normal text rebind borrows two instructions. Handing out a
        // binary body invalidates inline operands even on a prepared tape.
        self.edited_binary |= code.len() == 4;
        Some(code)
    }

    pub fn iter(&self) -> impl ExactSizeIterator<Item = BodyRef<'_>> {
        (0..self.len()).map(|i| self.at(i))
    }
}

#[cfg(feature = "syntax")]
impl Storage {
    fn code_mut(&mut self, index: usize) -> Option<&mut [super::Instruction]> {
        Some(match self {
            Storage::Owned(bodies) => &mut bodies.get_mut(index)?.code,
            Storage::Shared(bodies) => &mut Arc::get_mut(bodies.get_mut(index)?)?.code,
            #[cfg(all(feature = "pdf", not(target_family = "wasm")))]
            Storage::Packed(bodies) => bodies.code_mut(index)?,
        })
    }
}

impl Serialize for BodyTable {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.collect_seq(self.iter())
    }
}

impl From<Vec<Body>> for BodyTable {
    fn from(bodies: Vec<Body>) -> Self {
        Self::new(Storage::Owned(bodies))
    }
}

impl From<Vec<Arc<Body>>> for BodyTable {
    fn from(bodies: Vec<Arc<Body>>) -> Self {
        Self::new(Storage::Shared(bodies))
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
        assert!(matches!(loaded.bodies.storage, Storage::Owned(_)));
        let mut restored = script(None);
        restored.executable = loaded.link().unwrap();
        let mut shared = script(Some((&BodyCache::default(), &mut BodyCache::default())));
        assert_eq!(serde_json::to_vec(shared.image()).unwrap(), original);
        let Storage::Shared(bodies) = &shared.image().bodies.storage else {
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
            assert!(matches!(&program.image().bodies.at(1 + i).code[0],
                Instruction::Push(Value::Text(actual)) if actual == text));
        }
    }

    #[cfg(all(feature = "pdf", not(target_family = "wasm")))]
    #[test]
    fn print_rebinding_preserves_neighboring_bodies_and_both_wire_formats() {
        let mut owned = script(None);
        let save = |image: &Image| {
            let mut bytes = vec![];
            image.save_print(&mut bytes).unwrap();
            bytes
        };
        let bytes = save(owned.image());
        let load = |bytes: &[u8], count| {
            Program::from_print_image(bytes, count, &mut [], |_| unreachable!())
        };
        assert!(load(&bytes, 2).is_none());
        let mut packed = load(&bytes, 3).unwrap();
        let bodies = &packed.image().bodies;
        assert!(matches!(bodies.storage, Storage::Packed(_)));
        assert!(bodies.get(bodies.len()).is_none());
        assert!(bodies.get(usize::MAX).is_none());
        let replacements = ["新".into(), "🐈".into()];
        assert!(!packed.rebind_text(1, &replacements));
        assert_eq!(save(packed.image()), bytes);

        assert!(packed.rebind_text(0, &replacements));
        assert!(owned.rebind_text(0, &replacements));
        assert_eq!(save(packed.image()), save(owned.image()));
        assert_eq!(
            serde_json::to_vec(packed.image()).unwrap(),
            serde_json::to_vec(owned.image()).unwrap()
        );

        let mut corrupt = packed.into_image();
        corrupt.bodies.code_mut(2).unwrap()[0] = Instruction::Capture(1);
        assert!(load(&save(&corrupt), 3).is_none());
        assert_eq!(
            corrupt.link().unwrap_err(),
            LinkError {
                function: 2,
                input: Base::Bool
            }
        );
    }

    #[test]
    fn loading_keeps_the_public_boundary_and_rejects_corrupt_captures() {
        let program = script(None);
        assert!(matches!(program.image().bodies.storage, Storage::Owned(_)));
        let bytes = serde_json::to_vec(program.image()).unwrap();
        let mut image: Image = serde_json::from_slice(&bytes).unwrap();
        assert_eq!(serde_json::to_vec(&image).unwrap(), bytes);
        for value in [program.image(), &image] {
            assert!(value.public_body(0).is_some());
            assert!(value.public_body(1).is_none());
            assert!(value.public_body(usize::MAX).is_none());
        }
        assert_eq!(program.executable.run(1, Value::Bit(false), 1), None);
        image.bodies.code_mut(2).unwrap()[0] = Instruction::Capture(1);
        assert_eq!(
            image.link().unwrap_err(),
            LinkError {
                function: 2,
                input: Base::Bool
            }
        );
    }
}
