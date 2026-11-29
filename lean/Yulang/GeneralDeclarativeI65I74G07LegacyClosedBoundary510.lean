import Yulang.GeneralDeclarativeI65I74G07ConservativeTailBoundary509
import Yulang.GeneralDeclarativeI65I74G07ReadOriginalOutputs509
import Yulang.GeneralDeclarativeI65I74ClosedResidualEntry415

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open ClosedResidual415 (VerifiedClosed exactReport complete_residual_has_exact_selected_report415
  closed_R7_trace_model_meaning415 query415 parent_emits_actual_residual_child415)
open RetainedFull445 (liftProblem)
open GeneralDeclarations (DeclarationChecked)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralDeclarationPatterns (Pattern normalize lower)
open Checker408 (Problem)
open ClosedResidual415 (ClassifiedAs ReportEvidence)

theorem old_verified_closed_parent_does_not_have_the_generic_declaration_cert510
    {p : Problem} (old : VerifiedClosed p) :
    ¬ DeclarationChecked (authoredRegistry p.state.core.current).constructors
      (authoredRegistry p.state.core.current).roles old.parent.candidate.decl := by
  intro generic
  let cl := OpenTail414.tailRequirement old.parent.childRole old.parent.binder old.parent.clauseID
  have used : cl ∈ old.parent.candidate.decl.requirements := by
    rw [old.parent.clause]
    exact List.mem_cons_self
  have measure := generic.conservative cl used
  rw [old.parent.literal] at measure
  change GeneralDeclarationPatterns.ConservativeSmaller
    [.record old.rows.x (.app old.parent.intName []) (.var old.parent.binder)] [.var old.parent.binder]
    at measure
  apply conservative_goal_drops_a_tail_only_where_binder509 old.rows.x old.parent.binder
    (.app old.parent.intName []) (.var old.parent.binder) _ measure
  rfl

theorem the_old_verified_singleton_tail_only_request_has_no_generic_selected_frame510
    {p : Problem} (old : VerifiedClosed p) :
    ¬ Nonempty (OriginalSelectedFrame509 (liftProblem p) p.root) := by
  rintro ⟨f⟩
  have member : f.frame.decl ∈ visible p.state.core p.root := f.frame.inScope
  rw [old.parent.candidate.visibleOne] at member
  have same := List.mem_singleton.mp member
  exact old_verified_closed_parent_does_not_have_the_generic_declaration_cert510 old (same ▸ f.checked)

theorem exact_legacy_residual_selection_coexists_with_unavailable_generic_frame510
    {p : Problem} (old : VerifiedClosed p) :
    let r := exactReport old.parent.candidate.decl old.child.candidate.decl
    ClassifiedAs p.state p.root r ∧
      (∀ m, Fits p.state m → ReportEvidence p.state m p.root r) ∧
      old.parent.event.kids = [query415 p.root old.parent.childRole old.rows.residual] ∧
      ¬ Nonempty (OriginalSelectedFrame509 (liftProblem p) p.root) := by
  intro r
  have source : ClassifiedAs p.state p.root r := complete_residual_has_exact_selected_report415 old
  refine ⟨source,?_,parent_emits_actual_residual_child415 old.parent,
    the_old_verified_singleton_tail_only_request_has_no_generic_selected_frame510 old⟩
  intro m fit
  obtain ⟨e,t,summary,written⟩ := source
  exact ⟨e,t,summary,written,closed_R7_trace_model_meaning415 t m fit⟩

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
