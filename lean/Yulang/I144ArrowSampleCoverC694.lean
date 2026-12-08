import Yulang.I144FiniteGroundControlsC694

namespace Yulang.I144.C694.ArrowCover
open CommonFinite

theorem finite_arrow_union (a b c d : CommonFinite.Ty Row) (ri ro : Row) :
    ProducerEq leRow (.union (.arrow a ri b ro) (.arrow c ri d ro))
      (.arrow (.inter a c) ri (.union b d) ro) := by
  apply (producerEq_iff_probe _ _).mpr
  intro rank env obs
  cases rank <;> cases obs <;> simp [ProbeAt,ProbeStep,MaskedProbeStep]
  case succ.arrowArgument =>
    constructor
    · rintro ⟨h,k⟩ next obs (left | right)
      · exact h next obs left
      · exact k next obs right
    · intro h
      exact ⟨fun e o a => h e o (.inl a),fun e o c => h e o (.inr c)⟩

theorem meet_left (a b : Common.Ty) : Common.Subtype (.inter a b) a :=
  ((Common.common_inter_is_meet a b _).mp (Common.subtype_refl _)).1

theorem meet_right (a b : Common.Ty) : Common.Subtype (.inter a b) b :=
  ((Common.common_inter_is_meet a b _).mp (Common.subtype_refl _)).2

theorem arrow_union_factor (a b c d : Common.Ty) (ri ro : Common.Row) :
    Common.Equivalent (.union (Common.arrow a ri b ro) (Common.arrow c ri d ro))
      (Common.arrow (.inter a c) ri (.union b d) ro) := by
  refine ⟨?_,?_⟩
  · apply (Common.common_union_is_join _ _ _).mpr
    exact ⟨(Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr
      ⟨meet_left _ _,Common.rowLe_refl _,fun _ => producerLe_union_left _ _,Common.rowLe_refl _⟩,
      (Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr
      ⟨meet_right _ _,Common.rowLe_refl _,fun _ => producerLe_union_right _ _,Common.rowLe_refl _⟩⟩
  · intro depth
    cases depth with
    | zero => exact producerLe_union_left _ _
    | succ depth => exact (finite_arrow_union (leRow := Common.rowLe)
        (Common.observeTy depth a) (Common.observeTy depth b)
        (Common.observeTy depth c) (Common.observeTy depth d) ri ro).2

theorem arrow_extrema (arg ret : α → Common.Ty) (hi lo : α)
    (lower : ∀ t, Common.Subtype (arg lo) (arg t))
    (upper : ∀ t, Common.Subtype (ret t) (ret hi)) (ri ro : Common.Row) (out : Common.Ty) :
    (∀ t, Common.Subtype (Common.arrow (arg t) ri (ret t) ro) out) ↔
      Common.Subtype (Common.arrow (arg hi) ri (ret hi) ro) out ∧
      Common.Subtype (Common.arrow (arg lo) ri (ret lo) ro) out := by
  constructor
  · intro h; exact ⟨h hi,h lo⟩
  · rintro ⟨hh,ll⟩ t
    have bound : Common.Subtype (Common.arrow (arg t) ri (ret t) ro)
        (Common.arrow (.inter (arg hi) (arg lo)) ri (.union (ret hi) (ret lo)) ro) :=
      (Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr
        ⟨Common.subtype_trans (meet_right _ _) (lower t),Common.rowLe_refl _,
         Common.subtype_trans (upper t) (fun _ => producerLe_union_left _ _),Common.rowLe_refl _⟩
    exact Common.subtype_trans bound (Common.subtype_trans
      (arrow_union_factor (arg hi) (ret hi) (arg lo) (ret lo) ri ro).2
      ((Common.common_union_is_join _ _ _).mpr ⟨hh,ll⟩))

end Yulang.I144.C694.ArrowCover
