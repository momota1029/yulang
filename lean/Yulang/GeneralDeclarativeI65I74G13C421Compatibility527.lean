import Yulang.GeneralDeclarativeI65I74G13ActualPostfit527
import Yulang.GeneralDeclarativeI65I74RepeatedCentersEntry421

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalCenters527

open RepeatedCenters421 (Choice Choice.row Choice.tie actual_distinct_centers_generate_only_one_ordered_tie421)
open GeneralDeclarativeWhere319 (Capture)

theorem a_genuine_C421_pair_emits_its_exact_old_tie_with_two_actual_source_positions527
    {p : Checker408.Problem} (a : Choice p) (different : a.second.center ≠ a.first.center) :
    produceCenterTape527 Capture.center a.row.binders p.root.demand.arguments =
      [⟨a.binder,0,1,a.first.center,a.second.center⟩] := by
  have symm : a.first.center ≠ a.second.center := Ne.symm different
  simp [produceCenterTape527,readCenterReceiptAt527,firstOriginalIndex527,Choice.row,
    a.originalArgs,List.findIdx?_cons,List.range_succ,symm]

theorem the_actual_legacy_ordered_tie_is_recovered_without_rewriting_C421_527
    {p : Checker408.Problem} (a : Choice p) (different : a.second.center ≠ a.first.center) :
    (produceCenterTape527 Capture.center a.row.binders p.root.demand.arguments).map CenterReceipt527.equation =
      selectedCenterRows403 p.root a.row := by
  rw [a_genuine_C421_pair_emits_its_exact_old_tie_with_two_actual_source_positions527 a different,
    actual_distinct_centers_generate_only_one_ordered_tie421 a different]
  rfl

end Yulang.GeneralDeclarativeI65.I72.OriginalCenters527
