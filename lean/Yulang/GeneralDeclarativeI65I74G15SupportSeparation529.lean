import Yulang.GeneralDeclarativeI65I74G15WhereAt529
import Yulang.GeneralDeclarativeI65I72FiniteSupport402

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalWhere529

open GeneralDeclarativeI65 (AuthoredBodyFrame393 OriginalWhereRequest400)
open RetainedFull445 (FullProblem)
open CommonRoleOutermostResolver (Tree Summarizes)

theorem independent_support_at_an_original_need_retains_the_producer_and_its_typed_output529
    {R : SourcePrimitives} {p : FullProblem}
    {f : AuthoredBodyFrame393 p.old.state.core p.old.root} (x : SameSourceWhere529 R p f)
    (i : Nat) (n : OutputNeed p.old.state) (atSupport : x.needs[i]? = some n) :
    ∃ e : Event p.old.state n.producer, ∃ t : Tree,
      Nonempty (SourceTrace R p.old.state n.producer t (some e)) ∧
      Summarizes t (.selected n.dictionary) ∧ (e.outputs n.ordinal).receipt = n.expected ∧
      ¬ RootCycle p.old.state n.producer := by
  let witness := x.support.atOriginal i atSupport
  exact ⟨witness.event,witness.diagnostic,⟨witness.source⟩,witness.completion,
    witness.sameTypedOutput,exact_output_support_cannot_use_root_k2 witness⟩

private theorem transport_actual_trace_request529 {R : SourcePrimitives} {s : State}
    {q r : Request} {t : Tree} (same : q = r)
    (valid : ∃ e : Option (Event s q), Nonempty (SourceTrace R s q t e)) :
    ∃ e : Option (Event s r), Nonempty (SourceTrace R s r t e) := by
  cases same
  exact valid

theorem G15_never_uses_support_order_as_diagnostic_order_even_when_a_producer_is_a_where_request529
    {R : SourcePrimitives} {p : FullProblem}
    {f : AuthoredBodyFrame393 p.old.state.core p.old.root} (x : SameSourceWhere529 R p f)
    (i j : Nat) (c : GeneralDeclarations.Clause) (n : OutputNeed p.old.state)
    (atClause : f.decl.requirements[i]? = some c) (atSupport : x.needs[j]? = some n)
    (sameRequest : n.producer = OriginalWhereRequest400 p.old.root i (f.whereFor c)) :
    ∃ (t : Tree) (e : Option (Event p.old.state n.producer)),
      x.trees[i]? = some t ∧ Nonempty (SourceTrace R p.old.state n.producer t e) ∧
      Nonempty (ExactOutputSupport R p.old.state n) := by
  obtain ⟨t,e,atTree,actual⟩ :=
    every_original_clause_has_its_independent_diagnostic_derivation_at_the_same_ordinal529 x i c atClause
  obtain ⟨m, sourceAtSameRequest⟩ := transport_actual_trace_request529 sameRequest.symm ⟨e,actual⟩
  exact ⟨t,m,atTree,sourceAtSameRequest,⟨x.support.atOriginal j atSupport⟩⟩

theorem for_the_same_original_frame_only_exact_diagnostic_trees_determine_G15_report_identity529
    {R R' : SourcePrimitives} {p : FullProblem}
    {f : AuthoredBodyFrame393 p.old.state.core p.old.root}
    (x : SameSourceWhere529 R p f) (y : SameSourceWhere529 R' p f) :
    x.report = y.report ↔ x.trees = y.trees := by
  constructor
  · intro same
    have top := congrArg WhereReport529.tree same
    change Tree.selected f.decl.id x.trees = Tree.selected f.decl.id y.trees at top
    exact (Tree.selected.inj top).2
  · intro same
    simp [SameSourceWhere529.report,same]

end Yulang.GeneralDeclarativeI65.I72.OriginalWhere529
