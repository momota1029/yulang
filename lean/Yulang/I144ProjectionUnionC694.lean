import Yulang.I144UniversalArmProbeC694

namespace Yulang.I144.C694.TwoEndpoints
open CommonFinite

theorem finite_pair_union (a b c d : CommonFinite.Ty Row) :
    ProducerEq leRow (.union (.pair a b) (.pair c d))
      (.pair (.union a c) (.union b d)) := by
  apply (producerEq_iff_probe _ _).mpr
  intro rank env obs
  cases rank <;> cases obs <;>
    simp [ProbeAt,ProbeStep,MaskedProbeStep]

theorem pair_union_factor (a b c d : Common.Ty) :
    Common.Equivalent (.union (Common.pair a b) (Common.pair c d))
      (Common.pair (.union a c) (.union b d)) := by
  refine ⟨?_,?_⟩
  · apply (Common.common_union_is_join _ _ _).mpr
    exact ⟨(Common.common_pair_iff _ _ _ _).mpr
      ⟨fun _ => producerLe_union_left _ _,fun _ => producerLe_union_left _ _⟩,
      (Common.common_pair_iff _ _ _ _).mpr
      ⟨fun _ => producerLe_union_right _ _,fun _ => producerLe_union_right _ _⟩⟩
  · intro depth
    cases depth with
    | zero => exact producerLe_union_left _ _
    | succ depth =>
      exact (finite_pair_union (leRow := Common.rowLe)
        (Common.observeTy depth a) (Common.observeTy depth b)
        (Common.observeTy depth c) (Common.observeTy depth d)).2

theorem opposite_endpoints (p q : α → Common.Ty) (hi lo : α)
    (left : ∀ a, Common.Subtype (p a) (p hi))
    (right : ∀ a, Common.Subtype (q a) (q lo)) (target : Common.Ty) :
    (∀ a, Common.Subtype (Common.pair (p a) (q a)) target) ↔
      Common.Subtype (Common.pair (p hi) (q hi)) target ∧
      Common.Subtype (Common.pair (p lo) (q lo)) target := by
  constructor
  · intro all; exact ⟨all hi,all lo⟩
  · rintro ⟨topBound,bottomBound⟩ x
    have enter : Common.Subtype (Common.pair (p x) (q x))
        (Common.pair (.union (p hi) (p lo)) (.union (q hi) (q lo))) :=
      (Common.common_pair_iff _ _ _ _).mpr
        ⟨Common.subtype_trans (left x) (fun _ => producerLe_union_left _ _),
         Common.subtype_trans (right x) (fun _ => producerLe_union_right _ _)⟩
    have factor := (pair_union_factor (p hi) (q hi) (p lo) (q lo)).2
    have bottom := (Common.common_union_is_join _ _ _).mpr ⟨topBound,bottomBound⟩
    exact Common.subtype_trans enter (Common.subtype_trans factor bottom)

end Yulang.I144.C694.TwoEndpoints
