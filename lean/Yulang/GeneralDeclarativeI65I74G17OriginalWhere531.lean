import Yulang.GeneralDeclarativeI65I74G17Goal531
import Yulang.GeneralDeclarativeI65I74G15WhereAt529

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.ExactUnfinished531
open GeneralDeclarativeI65 (AuthoredBodyFrame393 OriginalWhereRequest400)
open OriginalWhere529
open RetainedFull445 (FullProblem)
open CommonRoleOutermostResolver (Tree)
open StructuralWhere428 (namedTraceWrites428)
open OriginalHandoff530 (retainOriginalNamedWrites530)

private theorem pending_trace_has_no_event_and_no_writes531
    {R : SourcePrimitives} {s : State} {q : Request} {e : Option (Event s q)}
    {tree : Tree} (t : SourceTrace R s q tree e) (isPending : tree = .pending) :
    e = none ∧ namedTraceWrites428 t = [] := by
  cases t with
  | rootK2 _ => cases isPending
  | other _ _ _ _ => exact ⟨rfl,rfl⟩
  | selected _ _ _ _ _ => cases isPending

/-- The exact G15 diagnostic is not replaced by a different where
request with the same demand shape. The held child had no Event, and
hence emitted no new rows; separate read support remains untouched. -/
theorem original_G15_pending_child_keeps_its_written_position_without_a_write531
    {R : SourcePrimitives} {p : FullProblem}
    {f : AuthoredBodyFrame393 p.old.state.core p.old.root}
    (x : SameSourceWhere529 R p f) (i : Nat) (c : GeneralDeclarations.Clause)
    (authored : f.decl.requirements[i]? = some c) (diagnostic : x.trees[i]? = some .pending) :
    ∃ t : SourceTrace R p.old.state (OriginalWhereRequest400 p.old.root i (f.whereFor c)) .pending none,
       (x.report.clauses[i]? = some (wireOfOriginalClause529 f i c)) ∧ namedTraceWrites428 t = [] := by
  obtain ⟨tree,event,read,⟨trace⟩⟩ :=
    every_original_clause_has_its_independent_diagnostic_derivation_at_the_same_ordinal529 x i c authored
  have same : tree = .pending := Option.some.inj (read.symm.trans diagnostic)
  subst tree
  have ⟨no,writes⟩ := pending_trace_has_no_event_and_no_writes531 trace rfl
  subst event
  exact ⟨trace,(exact_selected_report_preserves_every_original_clause_and_child529 x i c authored).1,writes⟩

theorem exact_G16_ordinary_base_is_unchanged_before_the_G17_guard531
    {R : SourcePrimitives} {p : FullProblem}
    {f : AuthoredBodyFrame393 p.old.state.core p.old.root} (x : SameSourceWhere529 R p f)
    (q : Request) :
    RootCycle (retainOriginalNamedWrites530 x).base q ↔ RootCycle p.state.base q :=
  Iff.rfl

theorem independently_reading_the_same_ordinary_graph_does_not_create_a_root_cycle531
    {s t : State} (q : Request) (same : s.core.current.ordinary = t.core.current.ordinary) :
    RootCycle s q ↔ RootCycle t q := by
  simp only [RootCycle,same]

end Yulang.GeneralDeclarativeI65.I72.ExactUnfinished531
