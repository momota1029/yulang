import Yulang.I143LiteralResume689

namespace Yulang.I143.C689.BaseOrder
open Common (Subtype)
open CommonFinite (ProbeAt producerLeAt_iff_probe)
open C685.ArrowShape (E)
open Yulang.Inference (Base)

/-- Base-literal tests are exact because each base type has its own
observable, not because a solver guesses a family instance. -/
theorem base_iff (a b : Base) : Subtype (.base a) (.base b) ↔ a = b := by
  constructor
  · intro h
    let e : E := ⟨fun _ => .top,fun _ => []⟩
    have probe : ProbeAt Common.rowLe 0 e (Common.observeTy 0 (.base b)) (.base b) := rfl
    exact (producerLeAt_iff_probe _ _ _).mp (h 0 0) e _ probe
  · rintro rfl
    exact Common.subtype_refl _

end Yulang.I143.C689.BaseOrder
