import Yulang.I143ConflictTag684

namespace Yulang.I143.C684.ConflictRankZero
open C681.Rectangles (T)
open C681.ArgumentProjection (observeArrow)
open C682.NestedEnvelope (target_zero)
open Common (Ty rowLe rowEmpty arrow Subtype)
open CommonFinite (ProducerLeAt producerLeAt_iff_probe)
open CommonEffectTypeNormalisation (bottom_subtype subtype_top)

def lower : Ty := arrow .top rowEmpty .bottom rowEmpty

theorem lower_bound (v : Fin 2 → Ty) : Subtype lower (ConflictTag.family v) := by
  have a : Subtype lower (arrow (v 0) rowEmpty (v 1) rowEmpty) :=
    C679.ArrowJoin.arrow_mono _ _ (subtype_top _) (bottom_subtype _)
  exact Common.subtype_trans a (((Common.common_union_is_join _ _ _).mp (Common.subtype_refl _)).2)

/-- The result slot can be pinned to bottom in the universal premise,
at any depth and rank; the repeated argument slot is still quantified. -/
theorem testing_bottom_result (d r : Nat) (Q : T) :
    (∀ v, ProducerLeAt rowLe r Q (Common.observeTy d (ConflictTag.family v))) ↔
      ∀ x, ProducerLeAt rowLe r Q
        (Common.observeTy d (ConflictTag.family (Fin.cases x (fun _ => .bottom)))) := by
  constructor
  · intro all x
    exact all _
  · intro one v
    have result : Subtype
        (.union (v 0) (arrow (v 0) rowEmpty .bottom rowEmpty)) (ConflictTag.family v) := by
      apply (Common.common_union_is_join _ _ _).mpr
      · exact ⟨((Common.common_union_is_join _ _ _).mp (Common.subtype_refl _)).1,
          Common.subtype_trans (C679.ArrowJoin.arrow_mono _ _ (Common.subtype_refl _)
            (bottom_subtype _)) (((Common.common_union_is_join _ _ _).mp (Common.subtype_refl _)).2)⟩
    apply (producerLeAt_iff_probe _ _ _).mpr
    intro e o h
    exact (producerLeAt_iff_probe _ _ _).mp (one (v 0)) e o
      ((producerLeAt_iff_probe _ _ _).mp (result d r) e o h)

theorem rank_zero_transfer (d : Nat) (Q : T)
    (all : ∀ v, ProducerLeAt rowLe 0 Q (Common.observeTy d (ConflictTag.family v))) :
    ProducerLeAt rowLe 0 Q (Common.observeTy d lower) := by
  let A : Ty := arrow .bottom rowEmpty .bottom rowEmpty
  have drop : Subtype (.union .bottom A) A :=
    (Common.common_union_is_join _ _ _).mpr ⟨bottom_subtype _,Common.subtype_refl _⟩
  have old : ProducerLeAt rowLe 0 Q (Common.observeTy d A) :=
    (producerLeAt_iff_probe _ _ _).mpr (fun e o h =>
      (producerLeAt_iff_probe _ _ _).mp (all (fun _ => .bottom)) e o
        ((producerLeAt_iff_probe _ _ _).mp (drop d 0) e o h))
  cases d with
  | zero => exact old
  | succ d =>
    change ProducerLeAt rowLe 0 Q (Common.observeTy (d+1) (arrow .bottom rowEmpty .bottom rowEmpty)) at old
    change ProducerLeAt rowLe 0 Q (Common.observeTy (d+1) (arrow .top rowEmpty .bottom rowEmpty))
    simp only [observeArrow] at old ⊢
    exact (target_zero _ _ _ _ _).mpr ((target_zero _ _ _ _ _).mp old)

end Yulang.I143.C684.ConflictRankZero
