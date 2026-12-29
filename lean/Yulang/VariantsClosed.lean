import Yulang.VariantsMerged

/-!
# Closed structural tags (spec/04-types.md §4.5)

For a resolved finite row, the encoding used in rows/source/symbols.rs
reverses record width once and payload variance twice. The theorem uses
StructuralBase's full structural preorder, including transitivity, joins
and meets. It assumes only that the chosen pure row compares with itself.

Tags here are already resolved to numbers. The outer label stands for
the private head. Freshness of that head, elaboration of written types,
generalization and solver correctness are outside this statement.
-/

namespace Yulang.Variants.Merged.Closed

open Yulang.StructuralBase
variable {E : Type} {le : E → E → Prop}

/-- Every supplied tag is allowed and its payload meets the declared type. -/
def Fits (le : E → E → Prop) (actual expected : Row Nat (Ty E)) : Prop :=
  ∀ k a, lookup k actual = some a →
    ∃ b, lookup k expected = some b ∧ Subtype le a b

private def sink (pureRow : E) (a : Ty E) : Ty E :=
  .arrow a pureRow (.base .unit) pureRow

private def table (pureRow : E) : List (Nat × Ty E) → Ty E
  | [] => .emptyRecord
  | (k, a) :: rest => .record k (sink pureRow a) (table pureRow rest)

def encode (head : Nat) (pureRow : E) (row : Row Nat (Ty E)) : Ty E :=
  .variant head (sink pureRow (table pureRow row.entries))

private theorem recordShape (e : E) (xs : List (Nat × Ty E)) : IsRecord (table e xs) := by
  induction xs with
  | nil => exact .empty
  | cons p _ ih => cases p; exact .field ih

private theorem tableLookup (e : E) (k : Nat) (xs : List (Nat × Ty E)) :
    (table e xs).lookup k = (Raw.lookup k xs).map (sink e) := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨i, value⟩
    by_cases h : k = i <;> simp [table, Raw.lookup, h, ih]

private def Fields (le : E → E → Prop) (s t : Ty E) : Prop :=
  ∀ k y, t.lookup k = some y → ∃ x, s.lookup k = some x ∧ Subtype le x y

-- Invert the three outer shapes even when a derivation passes through
-- arbitrary intermediate types. Each test is monotone in its second type.
private def Seen (le : E → E → Prop) (source : Ty E) : Ty E → Prop
  | .top => True
  | .union a b => Seen le source a ∨ Seen le source b
  | .inter a b => Seen le source a ∧ Seen le source b
  | .arrow a _ _ _ => match source with
    | .arrow b _ _ _ => Subtype le a b
    | _ => False
  | .variant k b => match source with
    | .variant i a => i = k ∧ Subtype le a b
    | _ => False
  | .record k v rest => Fields le source (.record k v rest)
  | .emptyRecord => True
  | _ => False

private theorem records {s t : Ty E} (recT : IsRecord t) :
    Seen le s t ↔ Fields le s t := by
  cases recT with
  | empty => simp [Seen, Fields, Ty.lookup]
  | field => rfl

private theorem preserves {a b : Ty E} (h : Subtype le a b) (s : Ty E) :
    Seen le s a → Seen le s b := by
  induction h with
  | refl => exact id
  | trans _ _ ab bc => exact fun ha => bc (ab ha)
  | bottom => exact fun ha => False.elim ha
  | top => exact fun _ => trivial
  | unionLeft => exact Or.inl
  | unionRight => exact Or.inr
  | unionElim _ _ ac bc => exact fun h => h.elim ac bc
  | interLeft => exact And.left
  | interRight => exact And.right
  | interIntro _ _ ca cb => exact fun h => ⟨ca h, cb h⟩
  | pair => exact fun ha => False.elim ha
  | variant sub =>
    intro ha
    cases s <;> simp only [Seen] at ha ⊢ <;> try contradiction
    exact ⟨ha.1, .trans ha.2 sub⟩
  | arrow sub =>
    intro ha
    cases s <;> simp only [Seen] at ha ⊢ <;> try contradiction
    exact .trans sub ha
  | record left right width depth =>
    rw [records left, records right]
    intro fields k y hy
    obtain ⟨x, hx⟩ := width k y hy
    obtain ⟨z, hz, zx⟩ := fields k x hx
    exact ⟨z, hz, .trans zx (depth k x y hx hy)⟩

private theorem fields_iff {s t : Ty E} (hs : IsRecord s) (ht : IsRecord t) :
    Subtype le s t ↔ Fields le s t := by
  constructor
  · intro sub
    exact (records ht).mp (preserves sub s ((records hs).mpr (fun _ x hx => ⟨x, hx, .refl x⟩)))
  · intro rel
    apply Subtype.record hs ht
    · intro k y hy
      obtain ⟨x, hx, _⟩ := rel k y hy
      exact ⟨x, hx⟩
    · intro k x y hx hy
      obtain ⟨z, hz, sub⟩ := rel k y hy
      cases Option.some.inj (hx.symm.trans hz)
      exact sub

private theorem sinks {a b : Ty E} {e : E} (he : le e e) :
    Subtype le (sink e a) (sink e b) ↔ Subtype le b a :=
  ⟨fun h => preserves h (sink e a) (show Subtype le a a from .refl a),
   fun h => .arrow h he (.refl _) he⟩

private theorem heads {a b : Ty E} {head : Nat} :
    Subtype le (.variant head a) (.variant head b) ↔ Subtype le a b := by
  constructor
  · intro h
    have seen : head = head ∧ Subtype le a b := preserves h (.variant head a)
      (show head = head ∧ Subtype le a a from ⟨rfl, .refl a⟩)
    exact seen.2
  · exact fun h => .variant h

private theorem tableHit {e : E} {k : Nat} {row : Row Nat (Ty E)} {v : Ty E} :
    (table e row.entries).lookup k = some v ↔ ∃ p, lookup k row = some p ∧ sink e p = v := by
  rw [tableLookup]
  exact Option.map_eq_some_iff

/-- Resolved tag rows compare exactly by tag inclusion and payload subtyping. -/
theorem encode_subtype_iff (head : Nat) (e : E) (he : le e e) (actual expected : Row Nat (Ty E)) :
    Subtype le (encode head e actual) (encode head e expected) ↔ Fits le actual expected := by
  unfold encode
  rw [heads, sinks he, fields_iff (recordShape ..) (recordShape ..)]
  constructor
  · intro h k a ha
    obtain ⟨v, hv, sub⟩ := h k (sink e a) (tableHit.mpr ⟨a, ha, rfl⟩)
    obtain ⟨b, hb, rfl⟩ := tableHit.mp hv
    exact ⟨b, hb, (sinks he).mp sub⟩
  · intro h k y hy
    obtain ⟨a, ha, rfl⟩ := tableHit.mp hy
    obtain ⟨b, hb, sub⟩ := h k a ha
    exact ⟨sink e b, tableHit.mpr ⟨b, hb, rfl⟩, (sinks he).mpr sub⟩

def empty : Row Nat (Ty E) := ⟨[], by simp⟩

theorem empty_subtype (head : Nat) (e : E) (he : le e e) (expected : Row Nat (Ty E)) :
    Subtype le (encode head e empty) (encode head e expected) := by
  rw [encode_subtype_iff head e he]
  simp [Fits, lookup, empty, Raw.lookup]

theorem into_empty_iff (head : Nat) (e : E) (he : le e e) (actual : Row Nat (Ty E)) :
    Subtype le (encode head e actual) (encode head e empty) ↔ actual.entries = [] := by
  rw [encode_subtype_iff head e he]
  constructor
  · intro h
    cases eq : actual.entries with
    | nil => rfl
    | cons p tail =>
      rcases p with ⟨k, a⟩
      obtain ⟨_, bad, _⟩ := h k a ((mem_iff_lookup k a actual).mp (by simp [eq]))
      cases bad
  · intro eq k a ha
    have mem := (mem_iff_lookup k a actual).mpr ha
    simp [eq] at mem

/-- Removing whole tags preserves the order, with no assumption that all are present. -/
theorem residual_mono (head : Nat) (e : E) (he : le e e) (handled : Nat → Bool)
    (actual expected : Row Nat (Ty E))
    (h : Subtype le (encode head e actual) (encode head e expected)) :
    Subtype le (encode head e (residual handled actual))
      (encode head e (residual handled expected)) := by
  rw [encode_subtype_iff head e he] at h ⊢
  intro k a ha
  cases hk : handled k with
  | true => simp [hk] at ha
  | false =>
    simp [hk] at ha
    obtain ⟨b, hb, sub⟩ := h k a ha
    exact ⟨b, by simp [hk, hb], sub⟩

/-- Only unguarded coverage of the whole payload belongs in `handled`. -/
theorem residual_into_empty_iff (head : Nat) (e : E) (he : le e e) (handled : Nat → Bool)
    (actual : Row Nat (Ty E)) :
    Subtype le (encode head e (residual handled actual)) (encode head e empty) ↔
      ∀ k a, lookup k actual = some a → handled k = true := by
  rw [into_empty_iff head e he, residual_empty_iff]

end Yulang.Variants.Merged.Closed
