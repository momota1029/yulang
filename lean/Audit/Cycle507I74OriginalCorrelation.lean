import Yulang.GeneralDeclarativeI65I74OriginalCorrelationProducer507
import Yulang.GeneralDeclarativeI65I74G06MixedFrameFixture500
import Yulang.GeneralDeclarativeI65I74CompletedMixedPositiveInterfaces506

set_option maxHeartbeats 50000000

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498.CorrelationAudit507
open Fixture500
open SourceSupport502
open RetainedFull445 (FullProblem)

open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralSourceMetadataRows291 (interpretation)

def firstClauseWires507 (alter : Perturbation500) : Option (List G06WhereWire499) :=
  let cur := (example500 alter).old.state.core.current
  let frame := frame500 alter
  match frame.decl.requirements[0]? with
  | none => none
  | some cl =>
    findOriginalWhereInputs507 cur.ordinary (authoredRegistry cur).constructors
      (interpretation cur.environment.source.snapshot) frame.names
      (frame.placement.compound cl) 0 cl.arguments

theorem both_actual_clauses_have_ordered_old_wires507 :
    ((firstClauseWires507 .none).map List.length) = some 1 ∧
    ((findOriginalWhereClause507 (site500 .none)).map List.length) = some 2 := by
  decide +kernel

/-- The first real clause is readable as ordinary arguments, but binder 14
is not the original open tail. That clause must not be promoted to a site. -/
theorem readable_clause_does_not_create_an_unrelated_open_site507 :
    (firstClauseWires507 .none).isSome = true ∧
    (readG06OriginalLocation498 (example500 .none) (frame500 .none) ⟨0,0,14,0,0⟩).isSome = false ∧
    (findDeclaredCorrelationAtOriginalFrame507 (site500 .none)).isSome = true := by
  decide +kernel

theorem existential_head_is_not_evidence_for_fixed_where_correlation507 :
    (streamOriginalMixedRoster506 (example500 .bind) 0 0 declaration500).isSome = true ∧
    (findOriginalWhereClause507 (site500 .bind)).isSome = true ∧
    (findDeclaredCorrelationAtOriginalFrame507 (site500 .bind)).isSome = false := by
  decide +kernel

theorem where_alone_does_not_repair_a_bad_native_issuer507 :
    (findOriginalWhereClause507 (site500 .issuer)).isSome = true ∧
    (findDeclaredCorrelationAtOriginalFrame507 (site500 .issuer)).isSome = false := by
  decide +kernel

#print axioms fixed_original_read_exists_exactly_for_old_read507
#print axioms fixed_original_range_exists_exactly_for_old_bounds507
#print axioms fixed_original_tracks_return_ordered_checked_paths507
#print axioms original_where_arg_search_exactly_the_old_judgment507
#print axioms original_where_clause_search_exactly_for_the_actual_ordered_child507
#print axioms returned_original_clause_proves_each_argument_in_the_same_existing_model507
#print axioms fixed_frame_head_list_search_has_exact_original_meaning507
#print axioms returned_original_correlation_packet_passes_unchanged_nat_checker507
#print axioms constructive_original_correlation_at_fixed_frame_is_exact507
#print axioms both_actual_clauses_have_ordered_old_wires507
#print axioms readable_clause_does_not_create_an_unrelated_open_site507
#print axioms existential_head_is_not_evidence_for_fixed_where_correlation507
#print axioms where_alone_does_not_repair_a_bad_native_issuer507

end Yulang.GeneralDeclarativeI65.I72.G06Scope498.CorrelationAudit507
