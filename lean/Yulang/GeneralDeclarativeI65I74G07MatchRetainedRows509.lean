import Yulang.GeneralDeclarativeI65I74G07EvaluateWrite509
import Yulang.GeneralDeclarativeI65I74ExplicitPickOutput419

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open RetainedFull445 (FullProblem)
open ExplicitPick419 (eqWrite eq_write419)
open Check408 (Write)
open CommonNominalFullCarrier (Ty)
open CommonRoleOutermostResolver (Dictionary)

def actualWriteEquation509 (m : I72.Model) (w : Write) : Option (Nat × Ty) :=
  (actualWriteType509 m w.typedRhs).map (fun v => (w.target.target,v))

theorem exact_physical_write_denotes_the_original_typed_row509 {s : I72.State}
    (m : I72.Model) (r : RetainedEquation s) :
    actualWriteEquation509 m (decodeRowWrite509 r) = r.output.receipt.actualEquation m := by
  unfold actualWriteEquation509 decodeRowWrite509
  rw [typed_rhs_code_preserves_actual_model_value509]
  rfl

theorem identical_physical_write_data_gives_identical_retained_meaning509 {s : I72.State}
    (m : I72.Model) (a b : RetainedEquation s) (same : decodeRowWrite509 a = decodeRowWrite509 b) :
    a.Means m ↔ b.Means m := by
  have semEq := (exact_physical_write_denotes_the_original_typed_row509 m a).symm.trans
    ((congrArg (actualWriteEquation509 m) same).trans (exact_physical_write_denotes_the_original_typed_row509 m b))
  have dest := congrArg (fun w : Write => w.target.target) same
  change a.target = b.target at dest
  unfold RetainedEquation.Means
  rw [semEq,dest]

def checkExistingWrite509 (p : FullProblem) (w : Write) : Bool :=
  p.state.retained.any (fun row => eqWrite (decodeRowWrite509 row) w)

theorem the_old_write_equality_checks_an_independently_stored_physical_row509 (p : FullProblem)
    (w : Write) :
    checkExistingWrite509 p w = true ↔
      ∃ row ∈ p.state.retained, decodeRowWrite509 row = w := by
  simp [checkExistingWrite509,List.any_eq_true,eq_write419]

def checkExistingTreeWrites509 {p q d} (t : OriginalSelectedTree508 p q d) : Bool :=
    (exactTreeWrites508 t).all (checkExistingWrite509 p)

theorem existing_tree_write_check_is_exact_for_every_reported_row509 {p q d}
    (t : OriginalSelectedTree508 p q d) :
    checkExistingTreeWrites509 t = true ↔
      ∀ w ∈ exactTreeWrites508 t, ∃ row ∈ p.state.retained, decodeRowWrite509 row = w := by
  simp [checkExistingTreeWrites509,List.all_eq_true,
    the_old_write_equality_checks_an_independently_stored_physical_row509]

theorem an_actual_event_with_matching_physical_writes_has_its_fixed_targets509 {p : FullProblem}
    {q : I72.Request} (e : Event p.old.state q) (m : I72.Model) (fit : FitsFull p.state m)
    (stored : ∀ w ∈ Check408.encodedEventWrites e,
      ∃ row ∈ p.state.retained, decodeRowWrite509 row = w) : FixedTargets m e := by
  intro i
  let exactRow : RetainedEquation p.state.base := ⟨q,e.frame,i,e.outputs i⟩
  have w : decodeRowWrite509 exactRow ∈ Check408.encodedEventWrites e := by
    rw [← physical_event_rows_reencode_the_same_demand_writes509 (p := p) e]
    exact List.mem_map.mpr ⟨exactRow, List.mem_ofFn.mpr ⟨i,rfl⟩, rfl⟩
  obtain ⟨found,member,same⟩ := stored _ w
  exact (identical_physical_write_data_gives_identical_retained_meaning509 m found exactRow same).mp
    (fit.2 found member)

mutual
theorem actual_tree_with_matching_rows_has_its_dictionary509 {p q d}
    (t : OriginalSelectedTree508 p q d) (m : I72.Model) (fit : FitsFull p.state m)
    (stored : ∀ w ∈ exactTreeWrites508 t, ∃ row ∈ p.state.retained,decodeRowWrite509 row = w) :
    DictionaryEvidence p.old.state m q d := by
  cases t with
  | node e pick kids =>
    exact .node e (semantic_node_in_signature _ _ e pick.node m fit.1)
      (an_actual_event_with_matching_physical_writes_has_its_fixed_targets509 e m fit
        (fun w existing => stored w (List.mem_append_left _ existing)))
      (actual_forest_with_matching_rows_has_its_dictionaries509 kids m fit
        (fun w existing => stored w (List.mem_append_right _ existing)))

theorem actual_forest_with_matching_rows_has_its_dictionaries509 {p qs ds}
    (t : OriginalSelectedForest508 p qs ds) (m : I72.Model) (fit : FitsFull p.state m)
    (stored : ∀ w ∈ exactForestWrites508 t, ∃ row ∈ p.state.retained,decodeRowWrite509 row = w) :
    DictionaryEvidenceForest p.old.state m qs ds := by
  cases t with
  | nil => exact .nil
  | cons h r =>
    exact .cons
      (actual_tree_with_matching_rows_has_its_dictionary509 h m fit
        (fun w existing => stored w (List.mem_append_left _ existing)))
      (actual_forest_with_matching_rows_has_its_dictionaries509 r m fit
        (fun w existing => stored w (List.mem_append_right _ existing)))
end

theorem checked_existing_writes_supply_same_model_dictionary_for_the_given_tree509 {p q d}
    (t : OriginalSelectedTree508 p q d)
    (checked : checkExistingTreeWrites509 t = true) (m : I72.Model)
    (fit : FitsFull p.state m) : DictionaryEvidence p.old.state m q d :=
  actual_tree_with_matching_rows_has_its_dictionary509 t m fit
    ((existing_tree_write_check_is_exact_for_every_reported_row509 t).mp checked)

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
