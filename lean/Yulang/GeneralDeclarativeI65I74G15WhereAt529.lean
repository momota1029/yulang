import Yulang.GeneralDeclarativeI65I74G15ExactSource529

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalWhere529

open GeneralDeclarativeI65 (AuthoredBodyFrame393 frameWhereKids400 OriginalWhereRequest400)
open RetainedFull445 (FullProblem)
open CommonRoleOutermostResolver (Tree)

theorem where_forest_at_actual_request_and_tree529 {R : SourcePrimitives} {s : State} :
    ∀ {qs : List Request} {ts : List Tree}, WhereForest R s qs ts →
    ∀ (i : Nat) {q : Request} {t : Tree}, qs[i]? = some q → ts[i]? = some t →
      ∃ e, Nonempty (SourceTrace R s q t e)
  | _,_,.nil,_,_,_,no,_ => by simp at no
  | _,_,.cons first tail,0,_,_,read,kind => by
    simp only [List.getElem?_cons_zero,Option.some.injEq] at read kind
    cases read
    cases kind
    exact ⟨_,⟨first⟩⟩
  | _,_,.cons _ tail,i+1,_,_,read,kind =>
    where_forest_at_actual_request_and_tree529 tail i
      (by simpa only [List.getElem?_cons_succ] using read)
      (by simpa only [List.getElem?_cons_succ] using kind)

theorem every_original_clause_has_its_independent_diagnostic_derivation_at_the_same_ordinal529
    {R : SourcePrimitives} {p : FullProblem}
    {f : AuthoredBodyFrame393 p.old.state.core p.old.root}
    (x : SameSourceWhere529 R p f) (i : Nat) (c : GeneralDeclarations.Clause)
    (lit : f.decl.requirements[i]? = some c) :
    ∃ (t : Tree) (e : Option (Event p.old.state (OriginalWhereRequest400 p.old.root i (f.whereFor c)))),
      x.trees[i]? = some t ∧
      Nonempty (SourceTrace R p.old.state (OriginalWhereRequest400 p.old.root i (f.whereFor c)) t e) := by
  have known := every_written_clause_keeps_its_same_instantiated_lexical_request529 f i c lit
  have knows : x.event.kids[i]? = some (OriginalWhereRequest400 p.old.root i (f.whereFor c)) := by
    simpa [Event.kids,x.frameExact] using known
  have ib : i < x.event.kids.length := List.getElem?_eq_some_iff.mp knows |>.1
  have fl := ordered_actual_where_forest_has_one_diagnostic_tree_for_each_literal_child529 x.children
  have it : i < x.trees.length := fl.symm ▸ ib
  let t := x.trees[i]
  have rt : x.trees[i]? = some t := List.getElem?_eq_getElem it
  obtain ⟨e,witness⟩ := where_forest_at_actual_request_and_tree529 x.children i knows rt
  exact ⟨t,e,rt,witness⟩

theorem two_actual_clause_ordinals_cannot_be_the_same_child_occurrence529
    {s : GeneralDeclarativeI65.State} {q : Request}
    (f : AuthoredBodyFrame393 s q) {i j : Nat} (c d : GeneralDeclarations.Clause)
    (same : (wireOfOriginalClause529 f i c).childOccurrence =
      (wireOfOriginalClause529 f j d).childOccurrence) : i = j := by
  have e : q.occurrence ++ [i] = q.occurrence ++ [j] := same
  simpa using List.append_cancel_left e

end Yulang.GeneralDeclarativeI65.I72.OriginalWhere529
