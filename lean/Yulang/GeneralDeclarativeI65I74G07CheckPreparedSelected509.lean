import Yulang.GeneralDeclarativeI65I74G07MatchRetainedRows509
import Yulang.GeneralDeclarativeI65I74ResidualWhereReceipt508

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open GeneralDeclarativeWitnessTree349 (eqTree eq_tree eqResult eq_result dictionaryTree)
open WhereAssociated432 (compareWrites432 compare_writes_exact432)
open OpenTail414 (checkGeneralWhereBounds496 check_general_where_bounds_exact496
  check_raw_K2_is_original_RootCycle496)
open CommonRoleOutermostResolver (Dictionary)

def checkPreparedResidualEndPoints509 {p : FullProblem} (s : SourceLedger502 p)
    (a : OriginalResidualSite508 p) (lo hi : EndpointShape508) (w : ValuePaths508) : Bool :=
  checkGeneralWhereBounds496 p.old.state.core.current.ordinary a.input &&
  decide (readEndpointShape508 s a.input.lower a.labels w.lo = some lo) &&
  decide (readEndpointShape508 s a.input.upper a.labels w.hi = some hi)

theorem prepared_endpoints_agree_exactly_with_the_independent_source509 {p : FullProblem}
    (s : SourceLedger502 p) (a : OriginalResidualSite508 p) (lo hi : EndpointShape508) :
    (∃ w, checkPreparedResidualEndPoints509 s a lo hi w = true) ↔ ResidualInputs508 s a lo hi := by
  constructor
  · rintro ⟨w,yes⟩
    simp only [checkPreparedResidualEndPoints509,Bool.and_eq_true,decide_eq_true_eq] at yes
    obtain ⟨sourceLo,pickedLo⟩ := (exact_endpoint_shape_uses_actual_route_and_order508 ..).mp ⟨w.lo,yes.1.2⟩
    obtain ⟨sourceHi,pickedHi⟩ := (exact_endpoint_shape_uses_actual_route_and_order508 ..).mp ⟨w.hi,yes.2⟩
    exact ⟨(check_general_where_bounds_exact496 ..).mp yes.1.1,sourceLo,sourceHi,pickedLo,pickedHi⟩
  · intro src
    obtain ⟨wl,rl⟩ := (exact_endpoint_shape_uses_actual_route_and_order508 ..).mpr ⟨src.lower,src.orderedLower⟩
    obtain ⟨wh,rh⟩ := (exact_endpoint_shape_uses_actual_route_and_order508 ..).mpr ⟨src.upper,src.orderedUpper⟩
    exact ⟨⟨wl,wh⟩,by simp [checkPreparedResidualEndPoints509,rl,rh,
      (check_general_where_bounds_exact496 ..).mpr src.bounds]⟩

structure PreparedSelectedWire509 where
  endpoints : ValuePaths508
  named : NamedPaths508

/-- Validate a report against an already original selected tree. The
tree and its same frame must be supplied by the real producer, not by
believing a positive report on the wire. -/
def checkPreparedSelected509 {p : FullProblem} {d : Dictionary}
    (s : SourceLedger502 p) (a : OriginalResidualSite508 p)
    (t : OriginalSelectedTree508 p p.old.root d) (_sameFrame : t.frame = a.frame)
    (k : G07Key508) (lo hi : EndpointShape508) (atUse : G07UseKey508)
    (r : Checker408.Result) (w : PreparedSelectedWire509) : Bool :=
  (!rawRootBit508 p) &&
    (decide (a.key = k) &&
      (eqTree r.tree (dictionaryTree d) &&
        (eqResult r.verdict (.selected d) &&
          (compareWrites432 r.writes (exactTreeWrites508 t) &&
            (checkExistingTreeWrites509 t &&
              (checkPreparedResidualEndPoints509 s a lo hi w.endpoints &&
                checkNamedWhere508 s a lo hi atUse w.named))))))

def IndependentPreparedSelection509 {p : FullProblem} {d : Dictionary}
    (s : SourceLedger502 p) (a : OriginalResidualSite508 p)
    (t : OriginalSelectedTree508 p p.old.root d)
    (k : G07Key508) (lo hi : EndpointShape508) (atUse : G07UseKey508)
    (r : Checker408.Result) : Prop :=
  ¬ RootCycle p.old.state p.old.root ∧
    a.key = k ∧
    r.tree = dictionaryTree d ∧ r.verdict = .selected d ∧ r.writes = exactTreeWrites508 t ∧
    (∀ w ∈ exactTreeWrites508 t, ∃ row ∈ p.state.retained, decodeRowWrite509 row = w) ∧
    ResidualInputs508 s a lo hi ∧ OriginalNamedSubtraction508 s a lo hi ∧
    ∃ u : OriginalResidualUse508 a, u.key = atUse ∧ G07WhereInputs508 u

theorem prepared_selected_checker_is_exact_for_the_given_original_candidate_tree509
    {p : FullProblem} {d : Dictionary}
    (s : SourceLedger502 p) (a : OriginalResidualSite508 p)
    (t : OriginalSelectedTree508 p p.old.root d) (sameFrame : t.frame = a.frame)
    (k : G07Key508) (l h : EndpointShape508) (u : G07UseKey508) (r : Checker408.Result) :
    (∃ w, checkPreparedSelected509 s a t sameFrame k l h u r w = true) ↔
      IndependentPreparedSelection509 s a t k l h u r := by
  have gate : (!rawRootBit508 p) = true ↔ ¬ RootCycle p.old.state p.old.root := by
    rw [← check_raw_K2_is_original_RootCycle496 p]
    change (!rawRootBit508 p) = true ↔ ¬ rawRootBit508 p = true
    cases rawRootBit508 p <;> decide
  constructor
  · rintro ⟨w,yes⟩
    simp only [checkPreparedSelected509,Bool.and_eq_true,decide_eq_true_eq,eq_tree,eq_result,
      compare_writes_exact432,gate,existing_tree_write_check_is_exact_for_every_reported_row509] at yes
    obtain ⟨safe,key,tree,verdict,writes,kept,endpoint,named⟩ := yes
    have inp := (prepared_endpoints_agree_exactly_with_the_independent_source509 ..).mp
      ⟨w.endpoints,endpoint⟩
    have use := (exact_named_where_receipt_targets_the_same_original_child508 ..).mp ⟨w.named,named⟩
    exact ⟨safe,key,tree,verdict,writes,kept,inp,use⟩
  · rintro ⟨safe,key,tree,verdict,writes,kept,endpoint,named,use⟩
    obtain ⟨e,he⟩ := (prepared_endpoints_agree_exactly_with_the_independent_source509 ..).mpr endpoint
    obtain ⟨n,hn⟩ := (exact_named_where_receipt_targets_the_same_original_child508 ..).mpr ⟨named,use⟩
    refine ⟨⟨e,n⟩,?_⟩
    simp only [checkPreparedSelected509,Bool.and_eq_true,decide_eq_true_eq,eq_tree,eq_result,
      compare_writes_exact432,gate,existing_tree_write_check_is_exact_for_every_reported_row509]
    exact ⟨safe,key,tree,verdict,writes,kept,he,hn⟩

theorem prepared_selected_checker_has_original_meaning_in_every_fit_of_the_same_state509
    {p : FullProblem} {d : Dictionary}
    (s : SourceLedger502 p) (a : OriginalResidualSite508 p)
    (t : OriginalSelectedTree508 p p.old.root d) (sameFrame : t.frame = a.frame)
    (k : G07Key508) (l h : EndpointShape508) (use : G07UseKey508)
    (r : Checker408.Result) (w : PreparedSelectedWire509)
    (ran : checkPreparedSelected509 s a t sameFrame k l h use r w = true)
    (m : I72.Model) (fit : FitsFull p.state m) : ExactResidualEvidence508 p s m (.selected k l h use r) := by
  obtain ⟨_,key,tree,verdict,writes,kept,inp,named,u,useEq,whereInputs⟩ :=
    (prepared_selected_checker_is_exact_for_the_given_original_candidate_tree509 s a t sameFrame k l h use r).mp ⟨w,ran⟩
  exact ⟨a,u,d,t,key,useEq,sameFrame,tree,verdict,writes,
    exact_residual_value_and_interval_do_not_invent_a_center_row508 inp m fit.1,
    fun mode => original_named_split_preserves_each_old_actual_capture_in_all_models508 named m fit.1 mode,
    (actual_where_child_keeps_its_ordinal_and_its_same_model_meaning508 u whereInputs m fit.1).2,
    actual_tree_with_matching_rows_has_its_dictionary509 t m fit kept⟩

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
