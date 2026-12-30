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

/-- Shapes of writes to a sequence through a reference. Each writer has
a resolved source family. A whole replacement can also clear the cell. -/
inductive Write where
  | index
  | append
  | replace

/-- The possible sources are fixed when a summary is reopened. We allow
any list from the declaration initially, and any number of writes. -/
inductive History (path : List Frame) (cell : Family F)
    (writers : List (Write × Family F)) : List (Value F) → Prop where
  | start {xs} (initial : items path cell (.list xs)) : History path cell writers xs
  | index {xs a i x} (earlier : History path cell writers xs)
      (allowed : (.index, a) ∈ writers) (valid : i < xs.length)
      (source : wrap path a.item x) : History path cell writers (xs.set i x)
  | append {xs a ys} (earlier : History path cell writers xs)
      (allowed : (.append, a) ∈ writers) (source : items path a (.list ys)) :
      History path cell writers (xs ++ ys)
  | replace {xs a ys} (earlier : History path cell writers xs)
      (allowed : (.replace, a) ∈ writers) (source : items path a (.list ys)) :
      History path cell writers ys

/-- Only an indexed write needs an inhabitant of the destination. Empty
initial contents are already enough to test append and replacement. -/
def Enabled (path : List Frame) (cell : Family F) (k : Write) : Prop :=
  k = .index → ∃ x, wrap path cell.item x

theorem history_iff (path : List Frame) (cell : Family F)
    (writers : List (Write × Family F)) (readers : List (Family F)) :
    (∀ xs, History path cell writers xs → items path cell (.list xs) ∧
      ∀ r ∈ readers, items path r (.list xs)) ↔
    (∀ k a, (k, a) ∈ writers → Enabled path cell k → Accepts a cell) ∧
    (∀ r ∈ readers, Accepts cell r) := by
  have empty : History path cell writers [] :=
    .start (by intro x hx; cases hx)
  constructor
  · intro safe
    constructor
    · intro k a allowed enabled
      cases k with
      | index =>
        obtain ⟨x, hx⟩ := enabled rfl
        have one : items path cell (.list [x]) := by
          intro y hy
          simpa [List.mem_singleton.mp hy] using hx
        exact (replacements_iff path a cell [x] 0 (by simp) one).mp
          fun _ hy => (safe _ (.index (.start one) allowed (by simp) hy)).1
      | append =>
        apply (input_iff path a cell).mp
        intro v hv
        cases v <;> try contradiction
        simpa only [List.nil_append] using (safe _ (.append empty allowed hv)).1
      | replace =>
        apply (input_iff path a cell).mp
        intro v hv
        cases v <;> try contradiction
        exact (safe _ (.replace empty allowed hv)).1
    · intro r hr
      apply (input_iff path cell r).mp
      intro v hv
      cases v <;> try contradiction
      exact (safe _ (.start hv)).2 r hr
  · rintro ⟨write, read⟩ xs h
    have holds : items path cell (.list xs) := by
      induction h with
      | start initial => exact initial
      | @index xs a i x _ allowed valid source ih =>
        have enabled : Enabled path cell .index :=
          fun _ => ⟨xs[i], ih _ (List.getElem_mem valid)⟩
        exact (replacements_iff path a cell xs i valid ih).mpr
          (write _ _ allowed enabled) x source
      | @append xs a ys _ allowed source ih =>
        have fit := (input_iff path a cell).mpr
          (write _ _ allowed (by intro h; cases h)) _ source
        intro x hx
        exact (List.mem_append.mp hx).elim (ih x) (fit x)
      | replace _ allowed source _ =>
        exact (input_iff path _ cell).mpr (write _ _ allowed (by intro h; cases h)) _ source
    exact ⟨holds, fun r hr => (input_iff path cell r).mpr (read r hr) _ holds⟩

end Yulang.AppliedItems
