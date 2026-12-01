import Yulang.GeneralDeclarativeI65I74OriginalG03bWireCheck566

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalG03b565

open RetainedFull445 (FullProblem)
open WhereSites450 (ParentSelection)
open WhereSites450.OriginalCohorts451
  (ActualPoint known_original_clause_has_actual_payload451)
open GeneralDeclarativeK2Alias321 (AliasCycle)
open GeneralDeclarativeGraphRows321 (observed)

/-- The actual parent roster really has an original named point at each
request position, not just a partial list of requests that were easy to read. -/
theorem every_original_position_has_a_named_point566 {p : FullProblem}
    (parent : ParentSelection p.old) (i : Nat) (q : I72.Request)
    (atOriginal : parent.children[i]? = some q) : Nonempty (ActualPoint q) := by
  cases atClause : parent.decl.requirements[i]? with
  | none =>
    simp [ParentSelection.children,GeneralDeclarativeI65.children,List.getElem?_map,
      List.getElem?_zipIdx,atClause] at atOriginal
  | some c =>
    obtain ⟨_,n,_,_,_,actual⟩ := known_original_clause_has_actual_payload451 parent atClause
    rw [atOriginal] at actual
    cases Option.some.inj actual
    exact ⟨⟨n,rfl⟩⟩

theorem exact_after_original_at566 {p : FullProblem} (parent : ParentSelection p.old)
    (s : RawState565) (g : FreshAfterGraph565) (exactGraph : ExactFreshAfterGraph565 parent s g)
    (i : Nat) (q : I72.Request) :
    g.originals[i]? = some (i,q) ↔ parent.children[i]? = some q := by
  rw [exactGraph.2.2]
  exact readFreshAfterGraph566_original_at parent s i q

theorem exact_after_root_reader_is_total_at_original566 {p : FullProblem} (parent : ParentSelection p.old)
    (s : RawState565) (g : FreshAfterGraph565) (exactGraph : ExactFreshAfterGraph565 parent s g)
    (i : Nat) (q : I72.Request) (atOriginal : parent.children[i]? = some q) :
    ∃ point : ActualPoint q, readOriginalRoot566 g i = some point.center := by
  obtain ⟨point⟩ := every_original_position_has_a_named_point566 parent i q atOriginal
  exact ⟨point,(readOriginalRoot566_exact g i point.center).mpr
    ⟨q,point,(exact_after_original_at566 parent s g exactGraph i q).mpr atOriginal,rfl⟩⟩

theorem any_exact_after_representation_has_the_same_positive_roots566 {p : FullProblem}
    (parent : ParentSelection p.old) (s : RawState565) (closed : ClosedOrdinaryPhase565 s)
    (g : FreshAfterGraph565) (exactGraph : ExactFreshAfterGraph565 parent s g)
    (i : Nat) (q : I72.Request) (point : ActualPoint q) (atOriginal : parent.children[i]? = some q) :
    (∃ wire, checkOriginalReturn566 g i wire = true) ↔ AliasCycle s (observed s) point.center := by
  have got := (exact_after_original_at566 parent s g exactGraph i q).mpr atOriginal
  have read := (readOriginalRoot566_exact g i point.center).mpr ⟨q,point,got,rfl⟩
  rw [←listed_return_cycle_iff566 exactGraph.2.1 closed point.center]
  simp only [checkOriginalReturn566,read,decide_eq_true_eq,readReturnEnd566_exact]

/-- Enumerating the same real marked edges in a different array order
does not change which original points have positive evidence. Individual
wires carry array indices, so this is not invariance of any bare wire. -/
theorem positive_existence_independent_of_exact_list_order566 {p : FullProblem}
    (parent : ParentSelection p.old) (s : RawState565) (closed : ClosedOrdinaryPhase565 s)
    (g h : FreshAfterGraph565) (hg : ExactFreshAfterGraph565 parent s g)
    (hh : ExactFreshAfterGraph565 parent s h)
    (i : Nat) (q : I72.Request) (atOriginal : parent.children[i]? = some q) :
    (∃ wire, checkOriginalReturn566 g i wire = true) ↔
      ∃ wire, checkOriginalReturn566 h i wire = true := by
  obtain ⟨point⟩ := every_original_position_has_a_named_point566 parent i q atOriginal
  exact (any_exact_after_representation_has_the_same_positive_roots566 parent s closed g hg i q point atOriginal).trans
    (any_exact_after_representation_has_the_same_positive_roots566 parent s closed h hh i q point atOriginal).symm

end Yulang.GeneralDeclarativeI65.I72.OriginalG03b565
