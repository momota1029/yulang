import Yulang.I143CheckedResolved688

/-! Distinct arrow arguments cannot in general be collapsed into a single
union-domain arrow. The witness is an actual finite contextual argument
observation, not a mismatch of display shape. -/
namespace Yulang.I143.C688.SameArrowBarrier
open Common (Ty rowEmpty rowLe Subtype)
open CommonFinite (ProbeAt producerLeAt_iff_probe)
open C685.ArrowShape (E atStep probe_eq)

def L : Ty := .base .int
def R : Ty := .base .bool
def U : Ty := .base .unit
def before : Ty := .inter (Common.arrow L rowEmpty U rowEmpty) (Common.arrow R rowEmpty U rowEmpty)
def collapsed : Ty := Common.arrow (.union L R) rowEmpty U rowEmpty

theorem forward_counterexample : ¬ Subtype before collapsed := by
  intro below
  let A : C681.Rectangles.T := .union (.base .int) (.base .bool)
  let env : E := ⟨fun _ => A,fun _ => []⟩
  have sees : ProbeAt rowLe 1 env (Common.observeTy 1 collapsed) (.arrowArgument 0) := by
    rw [probe_eq]
    exact fun _ _ ok => ok
  have impossible := (producerLeAt_iff_probe _ _ _).mp (below 1 1) env (.arrowArgument 0) sees
  change ProbeAt rowLe 1 env
    (.inter (.arrow (.base .int) rowEmpty (.base .unit) rowEmpty)
      (.arrow (.base .bool) rowEmpty (.base .unit) rowEmpty)) (.arrowArgument 0) at impossible
  rcases (CommonFinite.probeAt_inter _ _ _ _).mp impossible with l | r
  · rw [probe_eq] at l
    change atStep 1 A (.base .int) at l
    have q := l env (.base .int) rfl
    exact (by decide : Inference.Base.bool ≠ .int) q.2
  · rw [probe_eq] at r
    change atStep 1 A (.base .bool) at r
    have q := r env (.base .bool) rfl
    exact (by decide : Inference.Base.int ≠ .bool) q.1

end Yulang.I143.C688.SameArrowBarrier
