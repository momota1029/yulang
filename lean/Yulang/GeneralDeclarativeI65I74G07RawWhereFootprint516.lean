import Yulang.GeneralDeclarativeI65I74G07AllAuthoredExpressionReads516
import Yulang.GeneralDeclarativeI65I74G07CheckedFrameFootprint516

set_option maxHeartbeats 18000000
namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open GeneralDeclarativeI65 (AuthoredBodyFrame393)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeHead320 (Read)
open GeneralDeclarativeDemand320 (WhereArg)
open GeneralNominalCenteredHeadMatExpressions (translate Expr)
open GeneralDeclarationPatterns (Pattern variablesArgs)
open CommonRoleOutermostResolver (All₂)
open GeneralDeclarations (DeclarationChecked Clause)
open GeneralDeclarativeFrameReadback325 (sourceNames)
open GeneralDeclarativeProducedNames325 (output table)

private theorem all_reads_of_each_original_indexed_child_are_kept516 {n : Nat}
    (xs : Fin n → Expr) (i : Fin n) {name : Nat} (used : name ∈ allAuthoredReads516 (xs i)) :
    name ∈ allAuthoredReadsMany516 (List.ofFn xs) := by
  rw [all_authored_read_names_including_nominals_are_accumulated_in_source_order516]
  exact List.mem_flatMap.mpr ⟨xs i,List.mem_ofFn.mpr ⟨i,rfl⟩,used⟩

theorem raw_expression_reads_transport_when_every_actual_variable_capture_is_equal516
    {s mode addr code} {old new : Nat → Capture} (h : Read s old mode addr code)
    (agree : ∀ n ∈ allAuthoredReads516 code, old n = new n) :
    Read s new mode addr code := by
  induction h with
  | @capture name binder mode l u =>
    have eq := agree binder (by simp [allAuthoredReads516])
    exact .capture (by rw [← eq]; exact l) (by rw [← eq]; exact u)
  | primitive src expr wrote _ ih =>
    refine .primitive src expr wrote (fun i => ih i ?_)
    intro n used
    exact agree n (all_reads_of_each_original_indexed_child_are_kept516 expr i used)
  | nominal src expr wrote _ ih =>
    refine .nominal src expr wrote (fun i => ih i ?_)
    intro n used
    exact agree n (all_reads_of_each_original_indexed_child_are_kept516 expr i used)
  | record wrote _ _ left right =>
    exact .record wrote (left (fun n used => agree n (List.mem_append_left _ used)))
      (right (fun n used => agree n (List.mem_append_right _ used)))
  | variant wrote _ ih => exact .variant wrote (ih agree)
  | join wrote _ _ left right =>
    exact .join wrote (left (fun n used => agree n (List.mem_append_left _ used)))
      (right (fun n used => agree n (List.mem_append_right _ used)))

theorem a_where_argument_witness_needs_only_its_own_raw_pattern_variables516
    {s catalogue interp old new argument pattern}
    (agree : ∀ n ∈ Pattern.variables pattern, old n = new n)
    (h : WhereArg s catalogue interp old argument pattern) :
    WhereArg s catalogue interp new argument pattern := by
  obtain ⟨code,typed,tracked,l,c,u⟩ := h
  have xs := successful_authored_translation_preserves_all_raw_pattern_variables516 pattern typed
  have eq : ∀ n ∈ allAuthoredReads516 code, old n = new n := by
    rwa [xs]
  refine ⟨code,typed,?_,raw_expression_reads_transport_when_every_actual_variable_capture_is_equal516 l eq,
    raw_expression_reads_transport_when_every_actual_variable_capture_is_equal516 c eq,
    raw_expression_reads_transport_when_every_actual_variable_capture_is_equal516 u eq⟩
  intro n hit
  rw [← eq n (all_actual_endpoint_read_names_are_among_the_full_raw_authored_reads516 code hit)]
  exact tracked n hit

theorem all_original_where_argument_witnesses_transport_using_raw_capture_identity516
    {s c i old new args pats}
    (h : All₂ (WhereArg s c i old) args pats)
    (same : ∀ p ∈ pats, ∀ n ∈ Pattern.variables p, old n = new n) :
    All₂ (WhereArg s c i new) args pats := by
  induction h with
  | nil => exact .nil
  | cons head tail ih =>
    exact .cons (a_where_argument_witness_needs_only_its_own_raw_pattern_variables516
      (same _ List.mem_cons_self) head) (ih (fun p hp => same p (List.mem_cons_of_mem _ hp)))

theorem restore_finite_frame_preserves_each_capture_used_by_raw_where_source516
    {s q} (f : AuthoredBodyFrame393 s q) (checked : DeclarationChecked constructors roles f.decl)
    (c : Clause) (hc : c ∈ f.decl.requirements) (p : Pattern) (hp : p ∈ c.arguments)
    (n : Nat) (hn : n ∈ p.variables) :
    (restoreFiniteOriginalFrame516 f).names.input n = f.names.input n := by
  by_cases hOut : n ∈ f.decl.outputNames
  · exact reading_variable_slots_uses_only_input_names_and_actual_produced_outputs516
      (decoding_finite_where_rows_keeps_every_original_position_and_id516 f) checked _ _
      (decoding_finite_captures_keeps_all_original_input_binders516 f) n (.inr hOut)
  · have inside (ps : List Pattern) (pHere : p ∈ ps) : n ∈ variablesArgs ps := by
      induction ps with
      | nil => contradiction
      | cons x rest ih =>
        rcases List.mem_cons.mp pHere with eq | tail
        · subst x
          exact List.mem_append_left _ hn
        · exact List.mem_append_right _ (ih tail)
    have hvars := inside c.arguments hp
    have used : n ∈ originalInputFootprintNames516 f.decl :=
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨c,hc,hvars⟩)
    have eq := decoding_finite_captures_keeps_all_original_footprint_names516 f n used
    change (sourceNames f.decl (decodePlacementFootprint516 (captureOriginalFootprint516 f))
       (decodeInputFootprint516 (captureOriginalFootprint516 f))).input n =
      (sourceNames f.decl f.placement f.input).input n
    simp [sourceNames,table,hOut,eq]

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
