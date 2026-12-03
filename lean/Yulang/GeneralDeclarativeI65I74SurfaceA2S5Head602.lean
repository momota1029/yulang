import Yulang.GeneralDeclarativeI65I74SurfaceA2S5Goal602

/-! Support for the later roster proof: the actual S4 computation
connects the emitted receiver to its own item. This says nothing
about an observed physical path under a dictionary demand. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5
open SurfaceA1Goal570 (listKey receiverType itemType)
open CommonNominalFullCarrier (nominal)
open GeneralNominalCommonBridge (Assignment)

theorem successful_ordinary_solve_has_its_own_item_in_list
    {s : S4.Scheme} {param result : Assignment}
    (ran : S4.solveAssignment s param = some result) :
    (result (receiverType s.originalPrefix.callOwner)).1 =
    nominal listKey [.inl (result (itemType s.originalPrefix.callOwner)).1] := by
  cases rows : S4.solveRoster s param s.recs with
  | none => simp [S4.solveAssignment,rows] at ran
  | some rs =>
    cases it : S4.realSolvedItem rs s.item with
    | none => simp [S4.solveAssignment,rows,it] at ran
    | some t =>
      simp [S4.solveAssignment,rows,it] at ran
      subst result
      simp [S4.solvedValue, receiverType,itemType] <;> rfl

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5
