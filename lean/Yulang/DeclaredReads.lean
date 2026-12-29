import Yulang.OptionInputs

/-!
# Nominal patterns after declared reads (§3b.4, §4.1, §4.3, §4b.1)

A pattern consumes the result of a read. Its obligation quantifies over
every permitted input, including inputs absent from the current program.
For paths built from the projections below, this obligation is equivalent
to checking the leaf type. This also holds when reading an option or list
can fail. A successful read is the only one that supplies a payload.

The model uses the CaseValues pair encoding for products, required fields,
ordinary sequence indexing and the resolved prelude option. All unrelated
components are unrestricted. Resolution of the path, inference of the
leaf declaration, effects of evaluating an index and compilation are external.
-/
namespace Yulang.DeclaredReads

open CaseValues OptionInputs

variable {F : Type}

inductive Step where
  | first
  | last
  | field (key : Nat)
  | element (index : Nat)
  | present

def Step.source : Step → Ty F → Ty F
  | .first, a => Ty.pair a Ty.any
  | .last, a => Ty.pair Ty.any a
  | .field k, a => Ty.required k a
  | .element _, a => Ty.list a
  | .present, a => opt a

def Step.read : Step → Value F → Option (Value F)
  | .first, .pair x _ => some x
  | .last, .pair _ y => some y
  | .field k, .record fields => lookup k fields
  | .element i, .list values => values[i]?
  | .present, .variant 1 x => some x
  | _, _ => none

/-- A witness for an arbitrary legal payload. Even an index beyond
the end of every observed list has a witness of its own. -/
def Step.fill : Step → Value F → Value F
  | .first, x => .pair x (.record [])
  | .last, x => .pair (.record []) x
  | .field k, x => .record [(k, x)]
  | .element i, x => .list (List.replicate (i+1) x)
  | .present, x => just x

theorem Step.fill_read (s : Step) (x : Value F) : s.read (s.fill x) = some x := by
  cases s <;> simp [fill, read, lookup, just]

theorem Step.fill_source (s : Step) (a : Ty F) (x : Value F) (hx : a x) :
    s.source a (s.fill x) := by
  cases s with
  | first => exact ⟨hx, trivial⟩
  | last => exact ⟨trivial, hx⟩
  | field k => exact ⟨x, by simp [lookup], hx⟩
  | element i =>
    intro y hy
    have : y = x := (List.mem_replicate.mp hy).2
    exact this.symm ▸ hx
  | present => exact .inr ⟨x, rfl, hx⟩

theorem Step.sound (s : Step) (a : Ty F) (x y : Value F)
    (valid : s.source a x) (found : s.read x = some y) : a y := by
  cases s with
  | first =>
    cases x <;> simp [read] at found
    exact found ▸ valid.1
  | last =>
    cases x <;> simp [read] at found
    exact found ▸ valid.2
  | field k =>
    cases x <;> simp only [read, reduceCtorEq] at found
    obtain ⟨_, eq, h⟩ := valid
    exact Option.some.inj (eq.symm.trans found) ▸ h
  | element i =>
    cases x <;> simp only [read, reduceCtorEq] at found
    exact valid y (List.mem_of_getElem? found)
  | present =>
    rcases valid with rfl | ⟨z, rfl, hz⟩
    · contradiction
    · exact Option.some.inj found ▸ hz

def source : List Step → Ty F → Ty F
  | [], a => a
  | s :: ss, a => s.source (source ss a)

def read : List Step → Value F → Option (Value F)
  | [], x => some x
  | s :: ss, x => (s.read x).bind (read ss)

theorem sound (path : List Step) (a : Ty F) (x y : Value F)
    (valid : source path a x) (found : read path x = some y) : a y := by
  induction path generalizing x with
  | nil => exact Option.some.inj found ▸ valid
  | cons s ss ih =>
    obtain ⟨z, hz, hy⟩ := Option.bind_eq_some_iff.mp found
    exact ih z (s.sound _ _ _ valid hz) hy

theorem image_iff (path : List Step) (a : Ty F) (y : Value F) :
    (∃ x, source path a x ∧ read path x = some y) ↔ a y := by
  constructor
  · rintro ⟨x, valid, found⟩
    exact sound path a x y valid found
  · intro hy
    induction path with
    | nil => exact ⟨y, hy, rfl⟩
    | cons s ss ih =>
      obtain ⟨z, hz, found⟩ := ih
      exact ⟨s.fill z, s.fill_source _ _ hz, by simp [read, Step.fill_read, found]⟩

def accepts (path : List Step) (a b : Ty F) : Prop :=
  ∀ x y, source path a x → read path x = some y → b y

theorem accepts_iff (path : List Step) (a b : Ty F) :
    accepts path a b ↔ Ty.Le a b := by
  constructor
  · intro valid y hy
    obtain ⟨x, hx, h⟩ := (image_iff path a y).mpr hy
    exact valid x y hx h
  · exact fun sub x y hx h => sub y (sound path a x y hx h)

def owner (expected : Nat) : Ty F
  | .nominal actual _ _ => actual = expected
  | _ => False

/-- A nominal pattern requires its own declaration. No inhabitedness
is needed for a particular successful read. -/
theorem same_owner (path : List Step) (decl actual tag : Nat)
    (row : Variants.Merged.Row Nat (Ty F)) (x data : Value F)
    (valid : source path (Ty.nominals decl row) x)
    (found : read path x = some (.nominal actual tag data)) : actual = decl :=
  (sound path _ _ _ valid found).1

/-- For universal reads, a different owner is impossible provided that
the declared leaf has at least one value. Without that hypothesis the
semantic obligation at an empty leaf would be vacuous. -/
theorem owner_iff (path : List Step) (decl expected : Nat)
    (row : Variants.Merged.Row Nat (Ty F)) :
    accepts path (Ty.nominals decl row) (owner expected) ↔
      decl = expected ∨ Ty.Le (Ty.nominals decl row) Ty.never := by
  rw [accepts_iff]
  constructor
  · intro h
    by_cases same : decl = expected
    · exact .inl same
    right
    intro x hx
    cases x <;> try contradiction
    exact same (hx.1.symm.trans (h _ hx))
  · rintro (rfl | h) x hx
    · cases x <;> try contradiction
      exact hx.1
    · exact False.elim (h x hx)

end Yulang.DeclaredReads
