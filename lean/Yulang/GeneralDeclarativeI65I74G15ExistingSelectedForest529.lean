import Yulang.GeneralDeclarativeI65I74G15SupportSeparation529
import Yulang.GeneralDeclarativeI65I74G12EmitOriginalWhere526

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalWhere529

open RetainedFull445 (FullProblem)
open ResidualScope508 (SelectedEvent508 OriginalSelectedTree508 OriginalSelectedForest508 PhysicalOriginalFrame509)
open CommonRoleOutermostResolver (Tree Dictionary)
open GeneralDeclarativeWitnessTree349 (dictionaryTree dictionaryForest)
open GeneralDeclarativeI65 (frameWhereKids400)
open OriginalDefault526
open OriginalElection524
open SourceSupport502 (SourceLedger502)
open MergedAmbiguity522 (G09OriginalReader522)
open CandidateTape485 (PreElection485)

/-- The already certified positive old selection lane, with no new
support use. Elections carry an earlier exact candidate and node receipt. -/
def priorCertifiedSelection529 : SourcePrimitives where
  elected s q e needs := needs = [] ∧
    ∃ p : FullProblem, ∃ h : s = p.old.state,
      Nonempty (SelectedEvent508 (p := p) (q := q) (h ▸ e))
  other _ _ _ _ := False

theorem old_positive_original_selection_supplies_exactly_an_empty_support_lane529
    {p : FullProblem} {q : Request} {e : Event p.old.state q}
    (picked : SelectedEvent508 (p := p) e) : priorCertifiedSelection529.elected p.old.state q e [] :=
  ⟨rfl,p,rfl,⟨picked⟩⟩

mutual
def attachPriorSelectedTree529 {p : FullProblem} {q : Request} {d : Dictionary} :
    OriginalSelectedTree508 p q d →
      (e : Event p.old.state q) × SourceTrace priorCertifiedSelection529 p.old.state q
        (dictionaryTree d) (some e)
  | .node e picked kids =>
    ⟨e,by
      rw [dictionaryTree]
      exact .selected e picked.safeRaw (old_positive_original_selection_supplies_exactly_an_empty_support_lane529 picked)
        .nil (attachPriorSelectedForest529 kids)⟩

def attachPriorSelectedForest529 {p : FullProblem} {qs : List Request} {ds : List Dictionary} :
    OriginalSelectedForest508 p qs ds →
      WhereForest priorCertifiedSelection529 p.old.state qs (dictionaryForest ds)
  | .nil => by rw [dictionaryForest]; exact .nil
  | .cons head tail => by
    rw [dictionaryForest]
    exact .cons (attachPriorSelectedTree529 head).2 (attachPriorSelectedForest529 tail)
end

def sourceWhereOfPriorActualTree529 {p : FullProblem} {d : Dictionary}
    (t : OriginalSelectedTree508 p p.old.root d) :
    SameSourceWhere529 priorCertifiedSelection529 p t.frame :=
  match t with
  | .node e picked kids =>
    ⟨e,rfl,[],_,picked.safeRaw,
      old_positive_original_selection_supplies_exactly_an_empty_support_lane529 picked,.nil,
      attachPriorSelectedForest529 kids⟩

theorem old_actual_dictionary_tree_replays_as_same_G15_diagnostic_tree_without_new_support529
    {p : FullProblem} {d : Dictionary} (t : OriginalSelectedTree508 p p.old.root d) :
    (sourceWhereOfPriorActualTree529 t).report.tree = dictionaryTree d ∧
    (sourceWhereOfPriorActualTree529 t).needs = [] ∧
    DiagnosticClause529 t.frame (sourceWhereOfPriorActualTree529 t).report := by
  refine ⟨?_,?_,exact_selected_report_preserves_every_original_clause_and_child529
    (sourceWhereOfPriorActualTree529 t)⟩
  · cases t
    rw [dictionaryTree]
    rfl
  · cases t
    rfl

theorem the_existing_G12_compiler_produces_an_exact_original_diagnostic_forest_for_G15_529
    {p : FullProblem} {s : SourceLedger502 p} (read : G09OriginalReader522 s)
    (gate : Option PreElection485) (frames : List (PhysicalOriginalFrame509 p))
    (r : Checker408.Result) (ok : emitOriginalAuthoredWhere526 read gate frames = some r) :
    ∃ (seat : Seat524) (f : SelectedOutputFrame526 read seat) (ds : List Dictionary),
      ExactG10Winner524 read gate seat ∧
      r.tree = .selected f.frame.decl.id (dictionaryForest ds) ∧
      Nonempty (WhereForest priorCertifiedSelection529 (originalWhereSource526 frames).old.state
        (frameWhereKids400 f.frame) (dictionaryForest ds)) := by
  obtain ⟨tab,atTable,distinct,seat,f,w,kids,won,tape,source,rfl⟩ :=
    (the_complete_default_and_explicit_report_and_where_forest_reflect_the_original_typed_sources526
      read gate frames r).mp ok
  refine ⟨seat,f,kids.1,won,?_,⟨attachPriorSelectedForest529 kids.2⟩⟩
  unfold originalAuthoredResult526
  change dictionaryTree (.node f.frame.decl.id kids.1) = _
  rw [dictionaryTree]

end Yulang.GeneralDeclarativeI65.I72.OriginalWhere529
