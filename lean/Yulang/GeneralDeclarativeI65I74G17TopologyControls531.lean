import Yulang.GeneralDeclarativeI65I74G17OldEntry531
import Yulang.GeneralDeclarativeI65I74G17LiteralControls531

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.ExactUnfinished531

/-- Finite graph controls changing only the specified dependencies around
the real C434 output cell. These are not a second compiler for C434. -/
def extendDownstream531 (old : SupportWire531) (outside : PhysicalSite531) : SupportWire531 :=
  ⟨old.cells ++ [⟨outside,.structural⟩],old.edges ++ [(old.cells.length,0)]⟩

def noncyclicAround531 (old : SupportWire531) (outside : PhysicalSite531) : SupportWire531 :=
  ⟨old.cells ++ [⟨outside,.structural⟩],[(old.cells.length,0),(0,1)]⟩

def detachOutside531 (old : SupportWire531) (outside : PhysicalSite531) : SupportWire531 :=
  ⟨old.cells ++ [⟨outside,.structural⟩],old.edges⟩

theorem downstream_and_acyclic_controls_distinguish_the_actual_unfinished_cell531
    {s q} (o : PendingAssociated434.OriginalPendingWhere434 s q) (next : PhysicalSite531) :
    let base := literalEpisodeTape531 o
    inspectPending531 false (extendDownstream531 base next).table 4 = some .downstreamOfCycle ∧
      inspectPending531 false (noncyclicAround531 base next).table 4 = some .acyclic ∧
      scopedStatus531 false (detachOutside531 base next).table 4 = .outside ∧
      (extendDownstream531 base next).cells[1]? = some ⟨outputSite531 o.parent o.out,.unfinished⟩ := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem actual_completed_source_lookup_never_substitutes_the_same_occurrence_typing531 :
    readLiteralPending531 (LiteralPendingFixture531.problem 8) LiteralPendingFixture531.wire =
      some literalPendingReport531 ∧
    readLiteralPending531 (LiteralPendingFixture531.problem 8 [] false) LiteralPendingFixture531.wire = none ∧
    readLiteralPending531
      {LiteralPendingFixture531.problem 8 with root := ⟨[72,1],(LiteralPendingFixture531.request 8).demand⟩}
      LiteralPendingFixture531.wire = none := by
  decide +kernel

def fakeDownstreamAtOriginalRoot531 : ScopedReport531 :=
  {literalPendingReport531 with shape := some .downstreamOfCycle}

theorem exact_original_pending_report_rejects_wrong_cycle_position_even_with_same_table531 :
    checkScopedReport531 (LiteralPendingFixture531.problem 8).state (LiteralPendingFixture531.request 8)
      oldTape531 0 fakeDownstreamAtOriginalRoot531 = false := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.ExactUnfinished531
