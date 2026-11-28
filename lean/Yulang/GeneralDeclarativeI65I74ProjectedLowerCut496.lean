import Yulang.GeneralDeclarativeI65I74ExactEscape410
import Yulang.GeneralDeclarativeWitnessOrigins350

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414
open GeneralDeclarativeHead320 (State Equation)
open GeneralDeclarativeBounds319 (Bound)
open GeneralDeclarativeOrigins321 (restriction)
open GeneralDeclarativeLowerKnown321 (Alias Tag Knows constructorTag)
open GeneralDeclarativeWitnessOrigins350 (Table Attached support visible visible_iff)
open GeneralDeclarativeWitnessRank350 (rank atom)

/-- Bounds and explicit aliases are independent reasons for sharing
a cut. Only the first kind uses the order of the supplied ranks. -/
structure ProjectedLowerCut496 where
  bounds : List Nat
  classes : List Nat

def ProjectedLowerCut496.side (c : ProjectedLowerCut496) (n : Nat) : Nat :=
  rank c.classes (rank c.bounds n)

def boundOrder496 (s : State) (r : Nat → Nat) : Bool :=
  s.normal.ordinary.all (atom r) &&
    s.normal.intervals.all (fun edge => decide (r edge.1 ≤ r edge.2))

def respectsProjectedAlias496 (c : ProjectedLowerCut496) (row : Equation) : Bool :=
  match row.right with
  | .variable n => decide (c.side row.left = c.side n)
  | _ => true

def noConstructorInSide496 (c : ProjectedLowerCut496) (site : Nat) (row : Equation) : Bool :=
  if (constructorTag row.right).isSome then decide (c.side row.left ≠ c.side site) else true

def checkProjectedLowerCut496 (s : State) (t : Table) (site : Nat) (c : ProjectedLowerCut496) : Bool :=
  boundOrder496 s (rank c.bounds) &&
    ((visible t).all (respectsProjectedAlias496 c) &&
      (visible t).all (noConstructorInSide496 c site))

def ProjectedCutCertificate496 (s : State) (t : Table) (site : Nat)
    (c : ProjectedLowerCut496) : Prop :=
  (∀ f ∈ s.normal.ordinary, atom (rank c.bounds) f = true) ∧
  (∀ e ∈ s.normal.intervals, rank c.bounds e.1 ≤ rank c.bounds e.2) ∧
  (∀ a b, (⟨a,.variable b⟩ : Equation) ∈ visible t → c.side a = c.side b) ∧
  (∀ (row : Equation), row ∈ visible t → ∀ tag,
    constructorTag row.right = some tag → c.side row.left ≠ c.side site)

theorem check_projected_lower_cut_exact496 (s : State) (t : Table) (site : Nat)
    (c : ProjectedLowerCut496) :
    checkProjectedLowerCut496 s t site c = true ↔ ProjectedCutCertificate496 s t site c := by
  unfold checkProjectedLowerCut496 boundOrder496 ProjectedCutCertificate496
  simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a,b⟩,aliases,ends⟩
    refine ⟨a,b,?_,?_⟩
    · intro x y present
      simpa [respectsProjectedAlias496] using aliases _ present
    · intro row present tag tagged
      simpa [noConstructorInSide496,tagged] using ends _ present
  · intro h
    rcases h with ⟨a,b,aliases,ends⟩
    refine ⟨⟨a,b⟩,?_,?_⟩
    · intro row present
      obtain ⟨left,expr⟩ := row
      cases expr with
      | «variable» n => simpa [respectsProjectedAlias496] using aliases left n present
      | primitive | nominal | record | variant | join => rfl
    · intro row present
      cases tagged : constructorTag row.right with
      | none => simp [noConstructorInSide496,tagged]
      | some tag => simpa [noConstructorInSide496,tagged] using ends _ present _ tagged

theorem projected_bounds_are_monotone496 {s : State} {t : Table} {site c}
    (h : ProjectedCutCertificate496 s t site c) {a b} (le : Bound s.normal a b) :
    rank c.bounds a ≤ rank c.bounds b := by
  induction le with
  | refl => exact Nat.le_refl _
  | interval row => exact h.2.1 _ row
  | constraint row => exact of_decide_eq_true (h.1 _ row)
  | trans _ _ lo hi => exact Nat.le_trans lo hi

theorem projected_alias_preserves_cut496 {s : State} {t : Table} {site c}
    (attached : Attached s t) (h : ProjectedCutCertificate496 s t site c)
    {a b} (alias : Alias (restriction (support attached)) a b) : c.side a = c.side b := by
  induction alias with
  | bounds lo hi => exact congrArg (rank c.classes) (Nat.le_antisymm
      (projected_bounds_are_monotone496 h lo) (projected_bounds_are_monotone496 h hi))
  | forward edge => exact h.2.2.1 _ _ ((visible_iff attached _).mp edge)
  | backward edge => exact (h.2.2.1 _ _ ((visible_iff attached _).mp edge)).symm
  | trans _ _ a b => exact a.trans b

/-- An unsupported raw equation is not discarded as a type constraint.
Only this readiness proof uses the independently supplied projection. -/
theorem checked_projected_lower_cut_excludes_every_constructor496 {s : State} {t : Table}
    {site c} (attached : Attached s t) (checked : checkProjectedLowerCut496 s t site c = true) :
    ∀ tag, ¬ Knows (restriction (support attached)) site tag := by
  have h := (check_projected_lower_cut_exact496 s t site c).mp checked
  rintro tag ⟨row,present,alias,tagged⟩
  exact h.2.2.2 _ ((visible_iff attached _).mp present) _ tagged
    (projected_alias_preserves_cut496 attached h alias).symm

theorem any_supported_constructor_rejects_the_cut496 {s : State} {t : Table} {site : Nat}
    (attached : Attached s t) {tag} (known : Knows (restriction (support attached)) site tag)
    (c : ProjectedLowerCut496) : checkProjectedLowerCut496 s t site c = false := by
  cases ran : checkProjectedLowerCut496 s t site c
  · rfl
  · exact False.elim (checked_projected_lower_cut_excludes_every_constructor496 attached ran _ known)

end Yulang.GeneralDeclarativeI65.I72.OpenTail414
