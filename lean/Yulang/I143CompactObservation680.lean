import Yulang.I143DiagonalObservation680
import Yulang.I143RepeatedPartial680

/-! Reducing the independent result to bottom has no effect on the
argument observation that detects the remaining diagonal. The
representability result therefore applies to the exact one-axis
domain obligation, not just to the earlier family with varying result. -/
namespace Yulang.I143.C680.CompactObservation

open Yulang.I143.C679.NoFiniteProbes (edge inner varying)
open Common (Ty)
open DiagonalObservation (sees ideal)

def shape (a : Ty) : Ty := edge (inner a) .bottom

def compactIdeal (i j : Nat) : Prop :=
  ∃ a : Ty, sees (Common.observeTy 3 (shape a)) i j

theorem same_argument_observation (a : Ty) (i j : Nat) :
    sees (Common.observeTy 3 (shape a)) i j ↔
      sees (Common.observeTy 3 (varying a)) i j := by
  rfl

theorem exact (i j : Nat) : compactIdeal i j ↔ i = j :=
  (exists_congr (fun a => same_argument_observation a i j)).trans
    (DiagonalObservation.ideal_exact i j)

theorem no_concrete_exact_compact_domain (out : Ty) :
    ¬ ∀ i j, sees (Common.observeTy 3 out) i j ↔ compactIdeal i j := by
  intro exactOut
  apply DiagonalObservation.no_concrete_exact_observation out
  intro i j
  exact (exactOut i j).trans (exists_congr (fun a => same_argument_observation a i j))

end Yulang.I143.C680.CompactObservation
