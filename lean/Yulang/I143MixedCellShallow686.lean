import Yulang.I143MixedCellVariance686

/-! The variance obstruction is genuinely nested: when domains are
hidden by depth zero or argument checking disappears at rank zero,
the very same cell is covariant. -/
namespace Yulang.I143.C686.MixedCellShallow
open Common (rowEmpty rowLe)
open CommonFinite (ProbeAt ProducerLeAt producerLeAt_iff_probe)
open C681.Rectangles (T)
open C685.ArrowShape (probe_eq)
open MixedCellVariance (cell)

def tree (A B : T) : T := .inter A (.arrow A rowEmpty B rowEmpty)

theorem at_rank_zero (A A' B : T) (le : ProducerLeAt rowLe 0 A A') :
    ProducerLeAt rowLe 0 (tree A B) (tree A' B) := by
  apply (producerLeAt_iff_probe _ _ _).mpr
  intro e o seen
  rw [tree,CommonFinite.probeAt_inter] at seen
  rw [tree,CommonFinite.probeAt_inter]
  rcases seen with left | right
  · exact Or.inl ((producerLeAt_iff_probe _ _ _).mp le e o left)
  · right
    cases o <;> exact right

theorem at_depth_zero (A A' B : Common.Ty) (r : Nat)
    (le : ProducerLeAt rowLe r (Common.observeTy 0 A) (Common.observeTy 0 A')) :
    ProducerLeAt rowLe r (Common.observeTy 0 (cell A B)) (Common.observeTy 0 (cell A' B)) := by
  change ProducerLeAt rowLe r (.inter (Common.observeTy 0 A) (.arrow .bottom rowEmpty .bottom rowEmpty))
    (.inter (Common.observeTy 0 A') (.arrow .bottom rowEmpty .bottom rowEmpty))
  apply (producerLeAt_iff_probe _ _ _).mpr
  intro e o h
  apply (CommonFinite.probeAt_inter _ _ _ _).mpr
  exact ((CommonFinite.probeAt_inter _ _ _ _).mp h).elim
    (fun l => Or.inl ((producerLeAt_iff_probe _ _ _).mp le e o l)) Or.inr

theorem subtype_at_rank_zero (A A' B : Common.Ty) (d : Nat) (le : Common.Subtype A A') :
    ProducerLeAt rowLe 0 (Common.observeTy d (cell A B)) (Common.observeTy d (cell A' B)) := by
  cases d with
  | zero => exact at_depth_zero A A' B 0 (le 0 0)
  | succ d =>
    change ProducerLeAt rowLe 0
      (.inter (Common.observeTy (d+1) A) (.arrow (Common.observeTy d A) rowEmpty (Common.observeTy d B) rowEmpty))
      (.inter (Common.observeTy (d+1) A') (.arrow (Common.observeTy d A') rowEmpty (Common.observeTy d B) rowEmpty))
    apply (producerLeAt_iff_probe _ _ _).mpr
    intro e o seen
    apply (CommonFinite.probeAt_inter _ _ _ _).mpr
    rcases (CommonFinite.probeAt_inter _ _ _ _).mp seen with left | right
    · exact Or.inl ((producerLeAt_iff_probe _ _ _).mp (le (d+1) 0) e o left)
    · apply Or.inr
      cases o <;> exact right

end Yulang.I143.C686.MixedCellShallow
