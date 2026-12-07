import Yulang.I143ResultView681

namespace Yulang.I143.C681.ResultViewAudit
open Common (rowLe)
open CommonFinite (ProbeAt)
open Rectangles (T)

private def ctx : ResultView.E := ⟨fun _ => .top,fun _ => []⟩

theorem missing_output_is_not_top (rank : Nat) :
    ResultView.view (.top : T) = .top ∧
      ¬ ProbeAt rowLe rank ctx .top (.arrowResult .trivial) := by
  refine ⟨rfl,?_⟩
  intro bad
  exact ((ResultView.probe _ _ _ _).mp bad).1 rfl

end Yulang.I143.C681.ResultViewAudit

#print axioms Yulang.I143.C681.ResultView.meet_probe
#print axioms Yulang.I143.C681.ResultView.probe
#print axioms Yulang.I143.C681.ResultView.result_order
#print axioms Yulang.I143.C681.ResultView.target_full
#print axioms Yulang.I143.C681.ResultViewAudit.missing_output_is_not_top
