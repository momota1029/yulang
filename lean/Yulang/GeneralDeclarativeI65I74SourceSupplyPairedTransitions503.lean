import Yulang.GeneralDeclarativeI65I74SourceSupplyProbeLeaves503
import Yulang.FiniteWorklist

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open GeneralDeclarativeHead320 (Equation)
open GeneralNominalCenteredHeadMatExpressions (Expr)
open OpenTail414 (exactExpressionHead496)
open FiniteWorklist (Path)

def rigidMoves503 : Expr → List OriginProbeStep502
  | .record label _ _ => [.field label]
  | .variant label _ => [.variant label]
  | .primitive _ args => (List.range args.length).map .primitive
  | .nominal name args => (List.range args.length).map (.nominal name)
  | _ => []

theorem every_successful_rigid_step_is_in_its_computable_source_branch_list503
    {root child : Expr} {step : OriginProbeStep502}
    (ran : readRigidStep502 root step = some child) :
    step ∈ rigidMoves503 root := by
  cases step <;> cases root <;> try simp only [readRigidStep502] at ran <;> try contradiction
  · split at ran
    · rename_i labels
      subst_vars
      exact List.mem_cons_self
    · contradiction
  · split at ran
    · rename_i labels
      subst_vars
      exact List.mem_cons_self
    · contradiction
  · split at ran
    · apply List.mem_map.mpr
      exact ⟨_,List.mem_range.mpr (List.getElem?_eq_some_iff.mp ran).choose,rfl⟩
    · contradiction
  · split at ran
    · rename_i tags
      cases tags
      apply List.mem_map.mpr
      exact ⟨_,List.mem_range.mpr (List.getElem?_eq_some_iff.mp ran).choose,rfl⟩
    · contradiction

def rawPhysicalChases503 (rows : List Equation) : Expr × Expr → List (Expr × Expr)
  | (written,.variable n) =>
      (rows.filter fun row => decide (row.left = n)).map fun row => (written,row.right)
  | _ => []

def synchronizedMoves503 : Expr × Expr → List (Expr × Expr)
  | (written,physical) => (rigidMoves503 written).filterMap fun step => do
      let a ← readRigidStep502 written step
      let b ← readRigidStep502 physical step
      pure (a,b)

def pairedOriginNext503 (rows : List Equation) (current : Expr × Expr) : List (Expr × Expr) :=
  rawPhysicalChases503 rows current ++ synchronizedMoves503 current

theorem a_synchronized_move_recovers_one_actual_action_on_both_sides503
    {originNode to : Expr × Expr} (step : to ∈ synchronizedMoves503 originNode) :
    ∃ k, readRigidStep502 originNode.1 k = some to.1 ∧ readRigidStep502 originNode.2 k = some to.2 := by
  rcases originNode with ⟨w,h⟩
  rcases to with ⟨x,y⟩
  obtain ⟨k,_,ready⟩ := List.mem_filterMap.mp step
  simp only [bind,Option.bind_eq_some_iff] at ready
  obtain ⟨a,one,b,two,rfl,rfl⟩ := ready
  exact ⟨k,one,two⟩

theorem common_rigid_reads_create_a_real_synchronized_move503
    {originNode to : Expr × Expr} {k : OriginProbeStep502}
    (written : readRigidStep502 originNode.1 k = some to.1)
    (physical : readRigidStep502 originNode.2 k = some to.2) :
    to ∈ synchronizedMoves503 originNode := by
  rcases originNode with ⟨w,h⟩
  rcases to with ⟨x,y⟩
  exact List.mem_filterMap.mpr ⟨k,every_successful_rigid_step_is_in_its_computable_source_branch_list503 written,
    by simp [written,physical]⟩

theorem an_existing_raw_chase_does_not_advance_the_written_location503
    {rows : List Equation} {originNode to : Expr × Expr} (seen : to ∈ rawPhysicalChases503 rows originNode) :
    ∃ name, originNode.1 = to.1 ∧ originNode.2 = .variable name ∧
      (⟨name,to.2⟩ : Equation) ∈ rows := by
  rcases originNode with ⟨w,h⟩
  rcases to with ⟨x,y⟩
  cases h <;> try contradiction
  case «variable» name =>
    obtain ⟨row,filtered,pair⟩ := List.mem_map.mp seen
    obtain ⟨belongs,align⟩ := List.mem_filter.mp filtered
    have lhs : row.left = name := of_decide_eq_true align
    have rhs := congrArg Prod.snd pair
    have sameWritten : w = x := congrArg (fun a : Expr × Expr => a.fst) pair
    refine ⟨name,sameWritten,rfl,?_⟩
    rcases row with ⟨a,b⟩
    change a = name at lhs
    change b = y at rhs
    cases lhs
    cases rhs
    exact belongs

theorem any_paired_graph_path_has_a_shared_exact_written_and_physical_probe503
    {rows : List Equation} {originNode to : Expr × Expr}
    (moves : Path (pairedOriginNext503 rows) originNode to) :
    ∃ path, OriginProbe502 [] originNode.1 path to.1 ∧ OriginProbe502 rows originNode.2 path to.2 := by
  induction moves with
  | nil => exact ⟨[],.here,.here⟩
  | cons edge _ ih =>
    obtain ⟨path,written,physical⟩ := ih
    rcases List.mem_append.mp edge with chase | step
    · obtain ⟨name,asWritten,nameAt,row⟩ :=
        an_existing_raw_chase_does_not_advance_the_written_location503 chase
      exact ⟨path,asWritten.symm ▸ written,
        nameAt.symm ▸ (OriginProbe502.chase row physical)⟩
    · obtain ⟨step,one,two⟩ := a_synchronized_move_recovers_one_actual_action_on_both_sides503 step
      exact ⟨step::path,
        one_decoded_rigid_step_prepends_its_exact_source_path502 one written,
        one_decoded_rigid_step_prepends_its_exact_source_path502 two physical⟩

theorem the_first_move_of_a_written_probe_replays_with_no_ordinary_equation503
    {root leaf : Expr} {step : OriginProbeStep502} {rest : List OriginProbeStep502}
    (meaning : OriginProbe502 [] root (step::rest) leaf) :
    ∃ next, readRigidStep502 root step = some next ∧ OriginProbe502 [] next rest leaf := by
  cases meaning with
  | chase here _ => cases here
  | field proof => exact ⟨_,by simp [readRigidStep502],proof⟩
  | variant proof => exact ⟨_,by simp [readRigidStep502],proof⟩
  | primitive valid atArg proof => exact ⟨_,by simp [readRigidStep502,valid,atArg],proof⟩
  | nominal atArg proof => exact ⟨_,by simp [readRigidStep502,atArg],proof⟩

theorem an_empty_written_probe_does_not_change_its_expression503
    {root leaf : Expr} (meaning : OriginProbe502 [] root [] leaf) : root = leaf := by
  cases meaning with
  | here => rfl
  | chase there _ => cases there

theorem any_two_original_probes_with_same_actions_yield_a_paired_graph_path503
    {rows : List Equation} {written actual targetW targetA : Expr} {path : List OriginProbeStep502}
    (source : OriginProbe502 [] written path targetW)
    (physical : OriginProbe502 rows actual path targetA) :
    Path (pairedOriginNext503 rows) (written,actual) (targetW,targetA) := by
  induction physical generalizing written with
  | here =>
    cases an_empty_written_probe_does_not_change_its_expression503 source
    exact .nil _
  | chase there _ later =>
    refine .cons (List.mem_append_left _ ?_) (later source)
    apply List.mem_map.mpr
    exact ⟨_,List.mem_filter.mpr ⟨there,by simp⟩,rfl⟩
  | field next later =>
    obtain ⟨child,whereFrom,remains⟩ := the_first_move_of_a_written_probe_replays_with_no_ordinary_equation503 source
    exact .cons (List.mem_append_right _
      (common_rigid_reads_create_a_real_synchronized_move503 whereFrom (by simp [readRigidStep502]))) (later remains)
  | variant next later =>
    obtain ⟨child,whereFrom,remains⟩ := the_first_move_of_a_written_probe_replays_with_no_ordinary_equation503 source
    exact .cons (List.mem_append_right _
      (common_rigid_reads_create_a_real_synchronized_move503 whereFrom (by simp [readRigidStep502]))) (later remains)
  | primitive valid atArg next later =>
    obtain ⟨child,whereFrom,remains⟩ := the_first_move_of_a_written_probe_replays_with_no_ordinary_equation503 source
    exact .cons (List.mem_append_right _
      (common_rigid_reads_create_a_real_synchronized_move503 whereFrom (by simp [readRigidStep502,valid,atArg]))) (later remains)
  | nominal atArg next later =>
    obtain ⟨child,whereFrom,remains⟩ := the_first_move_of_a_written_probe_replays_with_no_ordinary_equation503 source
    exact .cons (List.mem_append_right _
      (common_rigid_reads_create_a_real_synchronized_move503 whereFrom (by simp [readRigidStep502,atArg]))) (later remains)

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
