import Yulang.DemandResult

/-!
# The greatest admissible field and tail for a record demand

For a proper target record, lookup fixes the first visible occurrence of
the new field. The tail is responsible for all other labels, with every
occurrence of the new label removed. Its order and all other duplicate
labels are preserved. A top demand still requires a record-compatible tail.

The bound itself is admissible and dominates every admissible pair. We do
not assume that replacing its tail by an arbitrary subtype preserves that
property. A type below the empty record need not be a syntactic record.
-/

namespace Yulang.Demand

open RecursiveEffects SignedStructural
open Inference (Comp)
open StructuralBase (IsRecord)
open StructuralDecisions (Comparison isRecord isRecord_exact)

variable {d : Nat} {K Op : Type}
local notation "M" => model d K
local notation "V" => rowView d K
local notation "C" => Comp M
local notation "T" => Ty d K

private def eraseField (l : Nat) : T → T
  | .record j a b =>
    if j = l then eraseField l b else .record j a (eraseField l b)
  | _ => .emptyRecord

private theorem erase_proper (l : Nat) {t : T} (proper : IsRecord t) :
    IsRecord (eraseField l t) := by
  induction proper with
  | empty => exact .empty
  | field _ ih =>
    rw [eraseField]
    split
    · exact ih
    · exact .field ih

private theorem erase_lookup (l j : Nat) (t : T) :
    (eraseField l t).lookup j = if j = l then none else t.lookup j := by
  induction t with
  | record k a b _ ih =>
    rw [eraseField]
    split
    · subst k
      rw [ih, StructuralBase.Ty.lookup]
      split <;> rfl
    · rename_i ne
      by_cases same : j = k
      · subst j
        simp [ne]
      · simp [StructuralBase.Ty.lookup, same, ih]
  | _ => simp [eraseField, StructuralBase.Ty.lookup]

/-- A result of none leaves the original existential rule in force. -/
def recordBound (l : Nat) (t : T) : Option (T × T) :=
  if isRecord t then some ((t.lookup l).getD .top, eraseField l t)
  else match t with
    | .top => some (.top, .emptyRecord)
    | _ => none

theorem recordBound_defined (l : Nat) (t : T) :
    (∃ p, recordBound l t = some p) ↔ t = .top ∨ IsRecord t := by
  unfold recordBound
  split
  · rename_i proper
    exact ⟨fun _ => .inr ((isRecord_exact t).mp proper), fun _ => ⟨_, rfl⟩⟩
  · rename_i bad
    have invalid : ¬ IsRecord t := fun h => bad ((isRecord_exact t).mpr h)
    cases t <;> simp [invalid]

private theorem by_fields {s t : T} (source : IsRecord s) (target : IsRecord t)
    (fields : ∀ j v, t.lookup j = some v → ∃ u, s.lookup j = some u ∧ Subtype u v) :
    Subtype s t := by
  refine .record source target ?_ ?_
  · intro j v he
    obtain ⟨u, hu, _⟩ := fields j v he
    exact ⟨u, hu⟩
  · intro j u v hu hv
    obtain ⟨a, ha, le⟩ := fields j v hv
    exact Option.some.inj (ha.symm.trans hu) ▸ le

private theorem record_fields {l : Nat} {a b t : T} (proper : IsRecord t)
    (le : Subtype (.record l a b) t) :
    IsRecord b ∧ ∀ j v, t.lookup j = some v →
      ∃ u, (Ty.record l a b).lookup j = some u ∧ Subtype u v := by
  have rows {x y z : Directed.Row d K} (xy : RowLe x y) (yz : RowLe y z) :
      RowLe x z := fun o h => yz o (xy o h)
  cases Comparison.complete (leRow := @RowLe d K) rows le with
  | refl =>
    cases proper with
    | field rest => exact ⟨rest, fun _ v hv => ⟨v, hv, .refl _⟩⟩
  | record src _ fields values =>
    cases src with
    | field rest =>
      refine ⟨rest, ?_⟩
      intro j v hv
      obtain ⟨u, hu⟩ := fields j v hv
      exact ⟨u, hu, (values j u v hu hv).sound⟩
  | top | interIntro | unionLeft | unionRight => cases proper

/-- A greatest feasible pair of bounds. Only the actual witnesses of the
record rule need to lie below this pair. -/
theorem recordBound_spec {l : Nat} {t : T} {p : T × T} (h : recordBound l t = some p) :
    Subtype p.2 .emptyRecord ∧ Subtype (.record l p.1 p.2) t ∧
    ∀ a b : T, Subtype b .emptyRecord → Subtype (.record l a b) t →
      Subtype a p.1 ∧ Subtype b p.2 := by
  unfold recordBound at h
  split at h
  · rename_i ok
    have proper := (isRecord_exact t).mp ok
    have rest := erase_proper l proper
    cases h
    refine ⟨StructuralBase.record_width_to_empty rest, ?_, ?_⟩
    · apply by_fields (.field rest) proper
      intro j v hv
      refine ⟨v, ?_, .refl _⟩
      by_cases same : j = l
      · subst j
        simp [hv]
      · simp [same, erase_lookup, hv]
    · intro a b _ le
      obtain ⟨tail, fields⟩ := record_fields proper le
      constructor
      · change Subtype a ((t.lookup l).getD .top)
        cases found : t.lookup l with
        | none => exact .top _
        | some v =>
          obtain ⟨u, hu, uv⟩ := fields l v found
          rw [StructuralBase.lookup_first] at hu
          exact (Option.some.inj hu).symm ▸ uv
      · apply by_fields tail rest
        intro j v hv
        rw [erase_lookup] at hv
        split at hv
        · contradiction
        · rename_i ne
          obtain ⟨u, hu, uv⟩ := fields j v hv
          exact ⟨u, by simpa [ne] using hu, uv⟩
  · split at h
    · cases h
      exact ⟨.refl _, .top _, fun _ _ shape _ => ⟨.top _, shape⟩⟩
    · contradiction

variable [DecidableEq K] {s : Op → Signature (model d K) K}
  {Γ : List (Binding (model d K) Op K (Fin d))} {l : Nat} {x y : Expr Op K (Fin d)}

theorem recordBound_iff {c : C} {p : T × T} (h : recordBound l c.1 = some p) :
    Typing M V s Γ (.record l x y) c ↔
      Typing M V s Γ x (p.1, c.2) ∧ Typing M V s Γ y (p.2, c.2) := by
  obtain ⟨tail, fits, greatest⟩ := recordBound_spec h
  rw [record_iff]
  constructor
  · rintro ⟨a, b, hx, hy, shape, le⟩
    obtain ⟨left, right⟩ := greatest a b shape le
    exact ⟨widen hx ⟨left, row_refl _⟩, widen hy ⟨right, row_refl _⟩⟩
  · rintro ⟨hx, hy⟩
    exact ⟨p.1, p.2, hx, hy, tail, fits⟩

end Yulang.Demand
