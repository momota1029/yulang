import Yulang.GeneralDeclarativeI65I74G07C410FoldedRanks511

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open GeneralDeclarativeHead320 (Equation Models environment)
open GeneralNominalCommonBridge (Assignment)
open CommonNominalFullCarrier (Equivalent Subtype)

theorem folded_bookkeeping_changes_neither_ordinary_equations_nor_fitting_assignments511
    (s : Raw511) (m : Assignment) :
    (foldFlatRowsIntoBounds511 s).equations = s.equations ∧
      (Models (foldFlatRowsIntoBounds511 s) m ↔ Models s m) := by
  refine ⟨rfl, ?_⟩
  constructor
  · intro fit
    exact ⟨⟨fit.1.1,fun b used => fit.1.2 b (List.mem_append_left _ used)⟩,fit.2⟩
  · intro fit
    refine ⟨⟨fit.1.1,?_⟩,fit.2⟩
    intro b seen
    change b ∈ s.normal.intervals ++ s.equations.flatMap flatBounds511 at seen
    rcases List.mem_append.mp seen with old|inserted
    · exact fit.1.2 _ old
    · obtain ⟨e,inRows,new⟩ := List.mem_flatMap.mp inserted
      cases e with
      | mk l r =>
        cases r <;> try contradiction
        next n =>
          have exactEq : Equivalent (m l).1 (m n).1 := fit.2 _ inRows
          change b ∈ [(l,n),(n,l)] at new
          rcases List.mem_cons.mp new with rfl|last
          · exact exactEq.1
          · obtain rfl := List.mem_singleton.mp last
            exact exactEq.2

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
