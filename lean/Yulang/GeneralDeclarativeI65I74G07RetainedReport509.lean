import Yulang.GeneralDeclarativeI65I74G07FrozenCounterexample509
import Yulang.GeneralDeclarativeI65I74ResidualSelectedMeaning508

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open CommonRoleOutermostResolver (Dictionary)

/-- An independently grounded review predicate, not a new resolver.
The original C508 predicate and G07Goal are unchanged. -/
def ExactRetainedResidualReport509 (p : FullProblem) (s : SourceLedger502 p) :
    G07Report508 → Prop
  | .rawRoot => RootCycle p.old.state p.old.root
  | .values k lo hi => ExactResidualReport508 p s (.values k lo hi)
  | .selected k lo hi useKey r => ¬ RootCycle p.old.state p.old.root ∧
    ∃ (a : OriginalResidualSite508 p) (u : OriginalResidualUse508 a) (d : Dictionary)
      (t : OriginalSelectedTree508 p p.old.root d),
      a.key = k ∧ u.key = useKey ∧ t.frame = a.frame ∧
      r.tree = GeneralDeclarativeWitnessTree349.dictionaryTree d ∧ r.verdict = .selected d ∧
      r.writes = exactTreeWrites508 t ∧
      ResidualInputs508 s a lo hi ∧ OriginalNamedSubtraction508 s a lo hi ∧ G07WhereInputs508 u ∧
      ActualFixedRowsTree508 t

theorem the_retained_report_still_implies_the_original_source_report509
    {p : FullProblem} (s : SourceLedger502 p) (r : G07Report508) (exact : ExactRetainedResidualReport509 p s r) :
    ExactResidualReport508 p s r := by
  cases r with
  | rawRoot | values => exact exact
  | selected =>
    obtain ⟨safe,a,u,d,t,eq,use,frame,tree,verdict,writes,src,named,whereRead,_⟩ := exact
    exact ⟨safe,a,u,d,t,eq,use,frame,tree,verdict,writes,src,named,whereRead⟩

theorem every_independently_retained_report_has_meaning_in_all_full_fits509
    {p : FullProblem} (s : SourceLedger502 p) (r : G07Report508) (h : ExactRetainedResidualReport509 p s r)
    (m : I72.Model) (fit : FitsFull p.state m) :
    ExactResidualEvidence508 p s m r := by
  cases r with
  | rawRoot => exact h
  | values =>
    obtain ⟨_,a,eq,values⟩ := h
    exact ⟨a,eq,values,exact_residual_value_and_interval_do_not_invent_a_center_row508 values m fit.1⟩
  | selected =>
    obtain ⟨_,a,u,d,t,eq,use,frame,tree,verdict,writes,src,named,whereRead,kept⟩ := h
    exact selected_residual_meaning_from_original_tree_and_exact_retention508 u d t
      ⟨eq,use,frame,tree,verdict,writes⟩ src named whereRead kept m fit

theorem the_unretained_counterexample_does_not_enter_the_retained_relation509 :
    ¬ ExactRetainedResidualReport509 Counterexample509.problem509 Counterexample509.ledger509
      Counterexample509.selectedReport509 := by
  intro accepted
  exact Counterexample509.original_selected_report_has_no_evidence_in_a_real_full_model509
    (every_independently_retained_report_has_meaning_in_all_full_fits509 _ _ accepted _
      (Counterexample509.both_target_assignments_fit_the_full_snapshot_with_no_retention509 .str))

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
