import Yulang.GeneralDeclarativeI65I74SurfaceA2S5PayloadComplete605

/-! Distinct physical ports in the same actual §10.21 assignment
can carry literally the same type. Keep the structural descent
separate from both raw solver ingress and the language K2 check. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Payload
open SurfaceA2Goal594 S1 S1.File596 S4 S5
open SurfaceA1Goal570 (RecBinder itemType receiverType returned labelKey)
open GeneralNominalCommonBridge (Assignment)

private theorem actual_item_and_written_return_use_the_same_solved_row
    {s : Scheme} {params actual : Assignment} {i : Nat} {r : RecBinder}
    (item : s.item = .recursive i r) (ran : solveAssignment s params = some actual) :
    (actual (itemType s.originalPrefix.callOwner)).1 = (actual (returned i)).1 := by
  unfold solveAssignment at ran
  cases solved : solveRoster s params s.recs with
  | none => simp [solved] at ran
  | some rows =>
    cases hit : lookupSolved rows i with
    | none => simp [solved,realSolvedItem,item,hit] at ran
    | some row =>
      simp [solved,realSolvedItem,item,hit] at ran
      subst actual
      have ni : returned i ≠ itemType s.originalPrefix.callOwner := by
        simp [returned,itemType] <;> omega
      have nr : returned i ≠ receiverType s.originalPrefix.callOwner := by
        simp [returned,receiverType] <;> omega
      have nir : itemType s.originalPrefix.callOwner ≠ receiverType s.originalPrefix.callOwner := by
        simp [itemType,receiverType]
      have div : returned i / 4 = i := by simp [returned]
      have rem : returned i % 4 = 0 := by simp [returned]
      simp [solvedValue,ni,nr,nir,div,rem,hit] <;> rfl

/-- Equality here is checked in the actual solved assignment, not
postulated because of a cache cycle. It neither collapses origin IDs
nor certifies a K2 decision on an arbitrary type or child pattern. -/
theorem actual_recursive_inspection_ports_are_distinct_but_carry_equal_solved_types
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {p : S4.Prepared}
    {i l entry port : Nat}
    (prepRan : prepareOriginal b q = some p)
    (prep : ExactPreparation b f q c p)
    (first : ExactOuter f q c p (.recordRoot i l entry port)) :
    port ≠ returned i ∧ (p.leastModel port).1 = (p.leastModel (returned i)).1 := by
  obtain ⟨r,_,item,_,_,_,_,_,_,portAt,_⟩ := first
  subst port
  have eq := actual_item_and_written_return_use_the_same_solved_row item
    (successful_preparation_preserves_its_own_computed_assignment prepRan)
  rw [prep.scheme.prefixExact.1] at eq
  refine ⟨?_,eq⟩
  simp [itemType,returned] <;> omega

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Payload
