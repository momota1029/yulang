import Yulang.DemandComponents
import Yulang.DemandAssume

/-!
# Indexing mandatory bounds

The isolated slots of a projected lambda need no reachability table.
Check a mandatory pair only from its lower side. For an optional
bound, consult just the opposite mandatory bounds at the same slot.
-/
namespace Yulang.Demand.Fixed

open Components SignedStructural
open Inference (Comp)

variable {n m d : Nat} {K : Type}
local notation "C" => Comp (model d K)
local notation "B" => Bound (Fin n) C
local notation "Index" => Vector (List (Fin m × C) × List (Fin m × C)) n

def table (xs : List B) := Buckets.collect single (vector (xs.map Circuit.atom))

private theorem lookup (xs : List B) (x : B) :
    (∃ i : Fin (xs.map Circuit.atom).length,
      x ∈ (vector (xs.map Circuit.atom))[i.val].atoms) ↔ x ∈ xs := by
  simp only [vector, Vector.getElem_mk, List.getElem_toArray, List.getElem_map,
    Circuit.atoms_atom, List.mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    exact List.getElem_mem ..
  · intro mem
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp mem
    exact ⟨⟨i, by simpa⟩, rfl⟩

private theorem lower (xs : List B) (i : Fin n) (a : C) :
    (∃ k, (k, a) ∈ (table xs)[i.val].1) ↔ Bound.lo i a ∈ xs := by
  rw [← lookup]
  simp only [table, Buckets.lower_iff, single, List.mem_singleton, exists_eq_left']

private theorem upper (xs : List B) (i : Fin n) (a : C) :
    (∃ k, (k, a) ∈ (table xs)[i.val].2) ↔ Bound.hi i a ∈ xs := by
  rw [← lookup]
  simp only [table, Buckets.upper_iff]

variable [DecidableEq K]

def allowed (rows : Index) : B → Bool
  | .lo i a => rows[i.val].2.all fun y => checkComp a y.2
  | .hi i a => rows[i.val].1.all fun x => checkComp x.2 a

private def Fits (xs : List B) (x : B) :=
  ∀ y ∈ xs, Bound.compatible (.isolated _) x y = true ∧ Bound.compatible (.isolated _) y x = true

theorem allowed_iff (xs : List B) (x : B) : allowed (table xs) x = true ↔ Fits xs x := by
  cases x with
  | lo i a =>
    rw [allowed, List.all_eq_true]
    constructor
    · rintro ok (⟨j, b⟩ | ⟨j, b⟩) mem
      · exact ⟨rfl, rfl⟩
      by_cases eq : i = j
      · subst j
        obtain ⟨k, hk⟩ := (upper ..).mpr mem
        exact ⟨by simpa only [Bound.compatible, Flow.refl, Bool.not_true, Bool.false_or]
          using (ok _ hk), rfl⟩
      · simp [Bound.compatible, Flow.isolated, eq]
    · rintro ok ⟨k, b⟩ mem
      simpa only [Bound.compatible, Flow.refl, Bool.not_true, Bool.false_or]
        using (ok _ ((upper xs i b).mp ⟨k, mem⟩)).1
  | hi i a =>
    rw [allowed, List.all_eq_true]
    constructor
    · rintro ok (⟨j, b⟩ | ⟨j, b⟩) mem
      · by_cases eq : i = j
        · subst j
          obtain ⟨k, hk⟩ := (lower ..).mpr mem
          exact ⟨rfl, by simpa only [Bound.compatible, Flow.refl, Bool.not_true, Bool.false_or]
            using (ok _ hk)⟩
        · simp [Bound.compatible, Flow.isolated, Ne.symm eq]
      · exact ⟨rfl, rfl⟩
    · rintro ok ⟨k, b⟩ mem
      simpa only [Bound.compatible, Flow.refl, Bool.not_true, Bool.false_or]
        using (ok _ ((lower xs i b).mp ⟨k, mem⟩)).2

def consistent (rows : Index) (xs : List B) := xs.all fun
  | .lo i a => allowed rows (.lo i a)
  | .hi .. => true

theorem consistent_iff (xs : List B) :
    consistent (table xs) xs = true ↔ ∀ x ∈ xs, allowed (table xs) x = true := by
  rw [consistent, List.all_eq_true]
  constructor
  · intro ok x hx
    cases x with
    | lo i a => exact ok _ hx
    | hi i a =>
      apply (allowed_iff ..).mpr
      rintro (⟨j, b⟩ | ⟨j, b⟩) hy
      · exact ((allowed_iff xs (.lo j b)).mp (ok _ hy) _ hx).symm
      · exact ⟨rfl, rfl⟩
  · rintro ok (⟨i, a⟩ | ⟨i, a⟩) mem
    · exact ok _ mem
    · rfl

/-- Do not build an index on a purely optional circuit. -/
def discharge (p : Circuit B) : Circuit B :=
  let xs := p.mandatory
  if xs.isEmpty then p else
    let rows := table xs
    if consistent rows xs then p.residual (allowed rows) else .no

theorem discharge_iff (p : Circuit B) :
    (discharge p).Feasible (.isolated _) ↔ p.Feasible (.isolated _) := by
  unfold discharge
  dsimp only
  split
  · rfl
  rw [Circuit.assume_iff (.isolated _) p _ (allowed_iff _), ← consistent_iff]
  split
  · rename_i ok
    simp only [ok, true_and]
  · rename_i bad
    simp [bad, Circuit.Feasible, Circuit.Holds]

end Yulang.Demand.Fixed
