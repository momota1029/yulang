import Yulang.GeneralDeclarativeI65I74G15Goal529

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalWhere529

open GeneralDeclarativeI65 (AuthoredBodyFrame393 frameWhereKids400
  OriginalWhereRequest400 literal_where_request_position400)
open RetainedFull445 (FullProblem)
open CommonRoleOutermostResolver (Tree)

theorem every_written_clause_keeps_its_same_instantiated_lexical_request529
    {s : GeneralDeclarativeI65.State} {q : Request} (f : AuthoredBodyFrame393 s q)
    (i : Nat) (c : GeneralDeclarations.Clause) (literal : f.decl.requirements[i]? = some c) :
    (frameWhereKids400 f)[i]? = some (OriginalWhereRequest400 q i (f.whereFor c)) := by
  have entry : f.clauses[i]? = some (f.whereFor c) := by
    simp [AuthoredBodyFrame393.clauses,literal]
  exact literal_where_request_position400 f entry

theorem ordered_actual_where_forest_has_one_diagnostic_tree_for_each_literal_child529
    {R : SourcePrimitives} {s : State} :
    ∀ {qs : List Request} {ts : List Tree}, WhereForest R s qs ts → ts.length = qs.length
  | _,_,.nil => rfl
  | _,_,.cons _ tail =>
    congrArg Nat.succ (ordered_actual_where_forest_has_one_diagnostic_tree_for_each_literal_child529 tail)

def SameSourceWhere529.trace {R : SourcePrimitives} {p : FullProblem}
    {f : AuthoredBodyFrame393 p.old.state.core p.old.root} (x : SameSourceWhere529 R p f) :
    SourceTrace R p.old.state p.old.root x.report.tree (some x.event) := by
  have same : x.event.frame.decl.id = f.decl.id := congrArg (fun f => f.decl.id) x.frameExact
  change SourceTrace R p.old.state p.old.root (.selected f.decl.id x.trees) (some x.event)
  exact same ▸ (.selected x.event x.safe x.selected x.support x.children)

theorem exact_selected_report_preserves_every_original_clause_and_child529
    {R : SourcePrimitives} {p : FullProblem}
    {f : AuthoredBodyFrame393 p.old.state.core p.old.root} (x : SameSourceWhere529 R p f) :
    DiagnosticClause529 f x.report := by
  intro i c original
  refine ⟨?_,every_written_clause_keeps_its_same_instantiated_lexical_request529 f i c original⟩
  change (originalClauseTape529 f)[i]? = _
  rw [clause_tape_uses_the_exact_literal_clause_at_each_physical_ordinal529]
  simp [readOriginalClause529,original]

theorem a_support_producer_does_not_occupy_a_literal_child_slot529
    {R : SourcePrimitives} {p : FullProblem}
    {f : AuthoredBodyFrame393 p.old.state.core p.old.root} (x : SameSourceWhere529 R p f) :
    x.report.tree = .selected f.decl.id x.trees ∧ x.trees.length = (frameWhereKids400 f).length := by
  refine ⟨rfl,?_⟩
  simpa [Event.kids,x.frameExact] using
    ordered_actual_where_forest_has_one_diagnostic_tree_for_each_literal_child529 x.children

theorem fixed_G15_goal_for_original_structural_where_and_separate_support529 : G15Goal := by
  intro _ R p ledger read gate seat f winner x
  refine ⟨x.report,checkWhereReport529 f.frame x.trees,rfl,?_,?_,⟨x.trace⟩,?_⟩
  · intro
    exact where_report_checker_compares_whole_tape_and_ordered_diagnostic_tree529 _ _ _
  · exact exact_selected_report_preserves_every_original_clause_and_child529 x
  · exact (a_support_producer_does_not_occupy_a_literal_child_slot529 x).2

end Yulang.GeneralDeclarativeI65.I72.OriginalWhere529
