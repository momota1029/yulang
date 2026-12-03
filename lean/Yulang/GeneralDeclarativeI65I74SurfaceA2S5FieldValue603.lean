import Yulang.GeneralDeclarativeI65I74SurfaceA2S5FieldLayout603
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5Ingress602

/-! Bind a stamped layout to the actual value returned at the original
recursive call item. This is a pre-inspection solver ingress, not an
assertion that where or K2 follows any specific physical edge. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5
open SurfaceA1Goal570 (RecBinder labelKey receiverType returned itemType)
open S4 S1 S1.File596
open GeneralNominalCommonBridge (Assignment)

private theorem found_solved_row_has_its_actual_field_run
    {s : Scheme} {param : Assignment} {xs : List (Nat × RecBinder)}
    {rs : List SolvedRow} {i : Nat} {row : SolvedRow}
    (run : solveRoster s param xs = some rs) (found : lookupSolved rs i = some row) :
    ∃ r, (i,r) ∈ xs ∧ row.owner = i ∧ row.binder = r ∧
      runFieldReturn s i r (param (returned i)).1 = some row.value := by
  induction xs generalizing rs with
  | nil =>
    simp [solveRoster] at run
    subst rs
    simp [lookupSolved] at found
  | cons ir tail ih =>
    obtain ⟨j,r⟩ := ir
    cases field : runFieldReturn s j r (param (returned j)).1 with
    | none => simp [solveRoster,field] at run
    | some t =>
      cases rem : solveRoster s param tail with
      | none => simp [solveRoster,field,rem] at run
      | some other =>
        simp [solveRoster,field,rem] at run
        subst rs
        by_cases same : j = i
        · subst j
          simp [lookupSolved] at found
          subst row
          exact ⟨r,by simp,rfl,rfl,field⟩
        · have next : lookupSolved other i = some row := by
            simpa [lookupSolved,same] using found
          obtain ⟨r0,mem,owner,binder,compiled⟩ := ih rem next
          exact ⟨r0,List.mem_cons_of_mem _ mem,owner,binder,compiled⟩

theorem actual_recursive_item_value_is_the_stamped_packed_output
    {f : File} {q : Nat} {c : Call} {s : Scheme} {i : Nat} {r : RecBinder}
    {param actual : Assignment}
    (data : ExactScheme f q c s) (itemRead : s.item = .recursive i r)
    (ran : solveAssignment s param = some actual) :
    (actual (itemType q)).1 =
      (FieldLayout.aliased i q).packed (labelKey r.field) (param (returned i)).1 := by
  unfold solveAssignment at ran
  cases solve : solveRoster s param s.recs with
  | none => simp [solve] at ran
  | some rs =>
    cases get : lookupSolved rs i with
    | none => simp [solve,realSolvedItem,itemRead,get] at ran
    | some row =>
      have ready : realSolvedItem rs s.item = some row.value := by simp [realSolvedItem,itemRead,get]
      simp [solve,ready] at ran
      subst actual
      obtain ⟨rb,mem,_,_,field⟩ := found_solved_row_has_its_actual_field_run solve get
      have written := (data.recsExact _ _).mp mem
      have original := data.itemExact
      rw [itemRead] at original
      have same := rec_at_position_has_a_unique_binder written original.1
      rw [same] at field
      have packed := (actual_authored_field_run_replays_its_stamped_layout_and_raw_edges
        data.prefixExact data.itemExact original.1 (param (returned i)).1).1
      rw [field] at packed
      have shape := Option.some.inj packed
      have callOwner := data.prefixExact.1
      simp [solvedValue,receiverType,itemType,callOwner,shape,layoutFor,activeAt,itemRead] <;> rfl

/-- The entry records the physical stamped call item; the list of
ports remembers the distinct authored return and RHS coordinates. -/
def readOriginalRecursiveLayout (b : ByteArray) (q : Nat) : Option (RecBinder × FieldLayout) := do
  let s ← lowerOriginal b q
  let .recursive i r := s.item | none
  return (r,layoutFor s i)

private theorem successful_preparation_has_the_same_original_scheme
    {b : ByteArray} {q : Nat} {p : Prepared}
    (ran : prepareOriginal b q = some p) : lowerOriginal b q = some p.scheme := by
  unfold prepareOriginal at ran
  cases fr : S1.Frame597.recoverLexicalTransfer b with
  | none => simp [fr] at ran
  | some _ =>
    cases dec : S3.lowerOriginal b with
    | none => simp [fr,dec] at ran
    | some _ =>
      cases sch : lowerOriginal b q with
      | none => simp [fr,dec,sch] at ran
      | some s =>
        cases run : solveAssignment s bottomParams with
        | none => simp [fr,dec,sch,run] at ran
        | some _ =>
          simp [fr,dec,sch,run] at ran
          subst p
          rfl

theorem authored_recursive_call_supplies_its_stamped_actual_item
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {i : Nat} {r : RecBinder}
    (auth : AuthoredFile b f) (call : CallAt f q c)
    {p : Prepared} (ran : prepareOriginal b q = some p)
    (chosen : p.scheme.item = .recursive i r) :
    readOriginalRecursiveLayout b q = some (r,.aliased i q) ∧
    (p.leastModel (itemType q)).1 =
      (FieldLayout.aliased i q).packed (labelKey r.field) (bottomParams (returned i)).1 := by
  obtain ⟨one,computed,ex⟩ := one_original_input_prepares_all_four_stages_without_selection auth call
  have same := Option.some.inj (computed.symm.trans ran)
  subst one
  have lower := successful_preparation_has_the_same_original_scheme ran
  refine ⟨?_,actual_recursive_item_value_is_the_stamped_packed_output ex.scheme chosen
    (successful_preparation_preserves_its_own_computed_assignment ran)⟩
  simp [readOriginalRecursiveLayout,lower,chosen,layoutFor,activeAt,ex.scheme.prefixExact.1]

/-- Another recursive declaration in the same source is not a selected
recursive layout for a call whose actual item is a named constructor. -/
theorem authored_named_item_cannot_borrow_a_recursive_item_layout
    {b : ByteArray} {q : Nat} {p : Prepared} {i : Nat} {name tag : String}
    (ran : prepareOriginal b q = some p) (chosen : p.scheme.item = .named i name tag) :
    readOriginalRecursiveLayout b q = none := by
  simp [readOriginalRecursiveLayout,successful_preparation_has_the_same_original_scheme ran,chosen]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5
