import Yulang.GeneralDeclarativeI65I74SurfaceA2S5InspectGoal604
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5Ingress602

/-! Support for the frozen statement: the head reader is tied to the
actual earlier preparation. These lemmas do not assert that a
candidate demand reaches this reader or that any return is followed. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect
open S4 S5 S1 S1.File596
open SurfaceA1Goal570 (key itemType receiverType returned labelKey)
open GeneralNominalCommonBridge (Assignment)

theorem actual_solver_at_named_item_has_the_literal_nominal_constructor
    {s : S4.Scheme} {param result : Assignment} {i : Nat} {name tag : String}
    (item : s.item = .named i name tag)
    (run : S4.solveAssignment s param = some result) :
    (result (itemType s.originalPrefix.callOwner)).1 = CommonNominalFullCarrier.nominal (key i) [] := by
  unfold S4.solveAssignment at run
  cases rows : S4.solveRoster s param s.recs with
  | none => simp [rows] at run
  | some table =>
    simp [rows,S4.realSolvedItem,item] at run
    subst result
    simp [S4.solvedValue,receiverType,itemType] <;> rfl

theorem actual_named_preparation_supports_its_original_first_head
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {p : S4.Prepared}
    {i : Nat} {name tag : String}
    (ran : prepareOriginal b q = some p)
    (ex : ExactPreparation b f q c p) (item : p.scheme.item = .named i name tag) :
    readPreparedOuter p q = some (.named i (key i) (itemType q)) ∧
      ExactOuter f q c p (.named i (key i) (itemType q)) := by
  have good := actual_solver_at_named_item_has_the_literal_nominal_constructor item
    (successful_preparation_preserves_its_own_computed_assignment ran)
  rw [ex.scheme.prefixExact.1] at good
  have origin := ex.scheme.itemExact
  rw [item] at origin
  refine ⟨?_,⟨name,tag,item,origin.2,origin.1,rfl,rfl,good⟩⟩
  simp [readPreparedOuter,item,good,CommonNominalFullCarrier.nominal]

theorem actual_recursive_preparation_supports_its_stamped_first_outer_head
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {p : S4.Prepared}
    {i : Nat} {r : SurfaceA1Goal570.RecBinder}
    (ran : prepareOriginal b q = some p)
    (ex : ExactPreparation b f q c p) (item : p.scheme.item = .recursive i r) :
    readPreparedOuter p q = some (.recordRoot i (labelKey r.field) 2 (itemType q)) ∧
      ExactOuter f q c p (.recordRoot i (labelKey r.field) 2 (itemType q)) := by
  have exactKind := ex.scheme.itemExact
  rw [item] at exactKind
  obtain ⟨origin,earlier,arg,op⟩ := exactKind
  have packed := actual_recursive_item_value_is_the_stamped_packed_output ex.scheme item
    (successful_preparation_preserves_its_own_computed_assignment ran)
  have stamp : layoutFor p.scheme i = .aliased i q := by
    simp [layoutFor,S4.activeAt,item,ex.scheme.prefixExact.1]
  refine ⟨?_,⟨r,arg,item,origin,earlier,op,rfl,rfl,rfl,rfl,packed⟩⟩
  simp only [readPreparedOuter,item,stamp]
  rfl

theorem first_outer_head_runner_reads_actual_prepared_original_item
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {p : S4.Prepared}
    (ran : prepareOriginal b q = some p) (ex : ExactPreparation b f q c p) :
    ∃ h, readPreparedOuter p q = some h ∧ ExactOuter f q c p h := by
  cases item : p.scheme.item with
  | named i name tag =>
    exact ⟨_,actual_named_preparation_supports_its_original_first_head ran ex item⟩
  | recursive i r =>
    exact ⟨_,actual_recursive_preparation_supports_its_stamped_first_outer_head ran ex item⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect
