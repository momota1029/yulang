import MaximalFlow668

namespace Dots.I134.C669
open Dots.I134.C668

variable {I A B : Type}

def addAnchor [DecidableEq I] (fixed : I → Option (List A)) (t : I) (row : List A) :
    I → Option (List A) := fun i => if i = t then some row else fixed i

def incrementalCeiling [DecidableEq A] (reach : I → I → Prop) [DecidableRel reach]
    (old : I → List A) (t : I) (row : List A) (i : I) : List A :=
  if reach i t then (old i).filter (fun a => decide (a ∈ row)) else old i

section
variable [DecidableEq I] [DecidableEq A] [DecidableEq B]
variable (palette : List A) (f : A → B) (vertices : List I) (all : ∀ i, i ∈ vertices)
variable (reach : I → I → Prop) [DecidableRel reach]
variable (fixed : I → Option (List A)) (display : I → List B)
variable (t : I) (row : List A) (free : fixed t = none)

local notation "Before" => ceilingRow palette f vertices reach fixed display
local notation "After" => ceilingRow palette f vertices reach (addAnchor fixed t row) display
include all free

theorem ceiling_membership_under_new_anchor (i : I) (a : A) :
    a ∈ After i ↔ a ∈ Before i ∧ (reach i t → a ∈ row) := by
  have old := ceiling_member palette f vertices all reach fixed display i a
  have new := ceiling_member palette f vertices all reach (addAnchor fixed t row) display i a
  rw [old,new]
  constructor
  · rintro ⟨p,d,h⟩
    refine ⟨⟨p,d,?_⟩,fun it => h t row it (by simp [addAnchor])⟩
    intro j r ij request
    by_cases e : j = t
    · subst j
      simp [free] at request
    · exact h j r ij (by simp [addAnchor,e,request])
  · rintro ⟨⟨p,d,h⟩,guard⟩
    refine ⟨p,d,?_⟩
    intro j r ij evidence
    by_cases e : j = t
    · subst j
      have h' : row = r := by simpa [addAnchor] using evidence
      exact h' ▸ guard ij
    · exact h j r ij (by simpa [addAnchor,e] using evidence)

theorem incremental_ceiling_exact (i : I) :
    After i = incrementalCeiling reach Before t row i := by
  unfold incrementalCeiling
  by_cases active : reach i t
  · rw [ite_eq_left active]
    unfold ceilingRow
    rw [List.filter_filter]
    apply List.filter_congr
    intro a h
    have found := ceiling_membership_under_new_anchor palette f vertices all reach fixed display t row free i a
    unfold ceilingRow at found
    simp only [List.mem_filter,h,true_and,active,true_implies] at found
    apply Bool.eq_iff_iff.mpr
    simpa only [Bool.and_eq_true,decide_eq_true_eq,and_comm] using found
  · rw [ite_eq_right active]
    unfold ceilingRow
    apply List.filter_congr
    intro a h
    have found := ceiling_membership_under_new_anchor palette f vertices all reach fixed display t row free i a
    unfold ceilingRow at found
    simp only [List.mem_filter,h,true_and,active,false_implies,and_true] at found
    exact Bool.eq_iff_iff.mpr found

def StepConditions (f : A → B) (reach : I → I → Prop)
    (fixed : I → Option (List A)) (display : I → List B)
    (old : I → List A) (t : I) (row : List A) : Prop :=
  Incl row (old t) ∧
  (∀ i r, reach i t → fixed i = some r → Incl r row) ∧
  ∀ i, reach i t → Incl (display i) (((old i).filter (fun a => decide (a ∈ row))).map f)

theorem insertion_conditions_exact
    (refl : ∀ i, reach i i) (trans : ∀ i j k, reach i j → reach j k → reach i k)
    (oldModel : ∃ v, BoundedRows palette v ∧ Flow reach v ∧ Extends fixed v ∧ Projects f display v) :
    (∃ v, BoundedRows palette v ∧ Flow reach v ∧ Extends (addAnchor fixed t row) v ∧ Projects f display v) ↔
      StepConditions f reach fixed display Before t row := by
  have oldTest := (ceiling_check_complete palette f vertices all reach refl trans fixed display).mp oldModel
  have rowUpdate := ceiling_membership_under_new_anchor palette f vertices all reach fixed display t row free
  have filterEq := incremental_ceiling_exact palette f vertices all reach fixed display t row free
  have test := ceiling_check_complete palette f vertices all reach refl trans (addAnchor fixed t row) display
  constructor
  · intro newModel
    obtain ⟨_,fixedNow,visible⟩ := test.mp newModel
    refine ⟨?_,?_,?_⟩
    · intro a ar
      have dest := (fixedNow t row (by simp [addAnchor])).2 a ar
      exact ((rowUpdate t a).mp dest).1
    · intro i r it oldAnchor a ar
      by_cases e : i = t
      · subst i
        simp [free] at oldAnchor
      · have same : addAnchor fixed t row i = some r := by simp [addAnchor,e,oldAnchor]
        have now := (fixedNow i r same).2 a ar
        exact ((rowUpdate i a).mp now).2 it
    · intro i it b visibleOld
      have v := (visible i).2 b visibleOld
      rw [filterEq i] at v
      simpa [incrementalCeiling,it] using v
  · rintro ⟨fits,compat,hasAll⟩
    apply test.mpr
    refine ⟨oldTest.1,?_,?_⟩
    · intro i r hr
      by_cases e : i = t
      · subst i
        have same : r = row := by simpa [addAnchor,eq_comm] using hr
        subst r
        exact ⟨fun a ha => ((rowUpdate t a).mp ha).2 (refl t),
          fun a ha => (rowUpdate t a).mpr ⟨fits a ha,fun _ => ha⟩⟩
      · have oldAnchor : fixed i = some r := by simpa [addAnchor,e] using hr
        have eq := oldTest.2.1 i r oldAnchor
        exact ⟨fun a ha => eq.1 a ((rowUpdate i a).mp ha).1,
          fun a ha => (rowUpdate i a).mpr ⟨eq.2 a ha,fun it => compat i r it oldAnchor a ha⟩⟩
    · intro i
      constructor
      · intro b hb
        obtain ⟨a,mem,eq⟩ := List.mem_map.mp hb
        exact (oldTest.2.2 i).1 _ (List.mem_map.mpr ⟨a,((rowUpdate i a).mp mem).1,eq⟩)
      · intro b hb
        rw [filterEq i]
        by_cases it : reach i t
        · simpa [incrementalCeiling,it] using hasAll i it b hb
        · simpa [incrementalCeiling,it] using (oldTest.2.2 i).2 b hb
end

#print axioms ceiling_membership_under_new_anchor
#print axioms incremental_ceiling_exact
#print axioms insertion_conditions_exact


theorem unchanged_rows_exact {I A : Type} [DecidableEq A]
    (reach : I → I → Prop) [DecidableRel reach] (v : I → List A)
    (t : I) (row : List A) (i : I) :
    incrementalCeiling reach v t row i = v i ↔ ¬ reach i t ∨ Incl (v i) row := by
  by_cases a : reach i t
  · rw [incrementalCeiling,ite_eq_left a]
    simp only [a,not_true_eq_false,false_or,Incl]
    constructor
    · intro eq y m
      have m' : y ∈ (v i).filter (fun z => decide (z ∈ row)) := eq.symm ▸ m
      exact of_decide_eq_true (List.mem_filter.mp m').2
    · intro guard
      apply List.filter_eq_self.mpr
      intro y h
      exact decide_eq_true (guard y h)
  · simp [incrementalCeiling,a]

#print axioms unchanged_rows_exact

end Dots.I134.C669
