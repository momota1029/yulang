import Yulang.StoredDeclarations

/-!
# Applied nominal elements in a shared sequence (§4.3, §4b.1, §6.5)

A resolved application gives every constructor its own payload type.
Absent alternatives have the empty payload type. A constructor carrying
a record can use that record's nominal type as its payload. No equality
of type argument syntax or injectivity of phantom parameters is needed.

We use only covariant, first-order paths. Views of an invariant element
require both directions. The caller supplies the resolved applications,
corresponding paths and a valid index. Extracting these data from syntax,
casts, and the representation of storage are outside the model.
-/
namespace Yulang.AppliedItems

open CaseValues StoredDeclarations

variable {F : Type}

structure Family (F : Type) where
  owner : Nat
  payload : Nat → Ty F

def Family.item (a : Family F) : Ty F
  | .nominal owner tag x => owner = a.owner ∧ a.payload tag x
  | _ => False

def Live (a : Family F) : Prop := ∃ tag x, a.payload tag x

def Accepts (a b : Family F) : Prop :=
  (Live a → a.owner = b.owner) ∧ ∀ tag, Ty.Le (a.payload tag) (b.payload tag)

/-- Recover the demand even if a given program never examines that tag. -/
theorem accepts_iff (a b : Family F) :
    Ty.Le a.item b.item ↔ Accepts a b := by
  constructor
  · intro h
    have allTags (t x) (hx : a.payload t x) :=
      h (.nominal a.owner t x) ⟨rfl, hx⟩
    exact ⟨fun ⟨t, x, hx⟩ => (allTags t x hx).1,
      fun t x hx => (allTags t x hx).2⟩
  · rintro ⟨same, bound⟩ x hx
    cases x <;> try contradiction
    exact ⟨hx.1.trans (same ⟨_, _, hx.2⟩), bound _ _ hx.2⟩

def items (path : List Frame) (a : Family F) : Ty F := Ty.list (wrap path a.item)

theorem input_iff (path : List Frame) (a b : Family F) :
    Ty.Le (items path a) (items path b) ↔ Accepts a b :=
  (wrap_iff (.field (.element 0) :: path) a.item b.item).trans (accepts_iff a b)

theorem shared_iff (path : List Frame) (a b : Family F) (populated : Live a) :
    (Ty.Le (items path a) (items path b) ∧ Ty.Le (items path b) (items path a)) ↔
      a.owner = b.owner ∧ ∀ tag x, a.payload tag x ↔ b.payload tag x := by
  rw [input_iff, input_iff]
  constructor
  · rintro ⟨⟨same, f⟩, _, g⟩
    exact ⟨same populated, fun t x => ⟨f t x, g t x⟩⟩
  · rintro ⟨same, eq⟩
    exact ⟨⟨fun _ => same, fun t x => (eq t x).mp⟩,
      fun _ => same.symm, fun t x => (eq t x).mpr⟩

theorem write_iff (a : Ty F) (xs : List (Value F)) (i : Nat)
    (atIndex : i < xs.length) (before : Ty.list a (.list xs)) (x : Value F) :
    Ty.list a (.list (xs.set i x)) ↔ a x := by
  constructor
  · exact fun h => h x (List.mem_set atIndex x)
  · intro hx v hv
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
    rw [List.getElem_set]
    split
    · exact hx
    · exact before _ (List.getElem_mem _)

/-- Every possible replacement from the source is safe precisely when
its owner (if inhabited) and each possible payload meet the demand. -/
theorem replacements_iff (path : List Frame) (a b : Family F) (xs : List (Value F))
    (i : Nat) (atIndex : i < xs.length) (before : items path b (.list xs)) :
    (∀ x, wrap path a.item x → items path b (.list (xs.set i x))) ↔ Accepts a b := by
  simp only [items, write_iff _ xs i atIndex before]
  exact (wrap_iff path a.item b.item).trans (accepts_iff a b)

end Yulang.AppliedItems
