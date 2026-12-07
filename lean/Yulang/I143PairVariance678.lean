import Yulang.CommonCanonicalShapes
import Yulang.CommonEffectTypeNormalisation
import Yulang.CommonBoundCoalescing

/-! An exact mixed-variance fragment for a future I-143 residual pass.
This is not used by the frozen C678 resumption algorithm. -/
namespace Yulang.I143.C678.PairVariance

open Common (Ty Row Subtype pair arrow)
open CommonEffectUniversalArms (union_le_iff)
open CommonEffectTypeNormalisation (subtype_top bottom_subtype)

/-- A single type can vary in both coordinates: the two extrema can be
sampled at different inputs because pair observations split by coordinate.
This does not commute any existential row witness across a universal. -/
theorem independent_pair_extrema {α : Type} (l r : α → Ty) (il ir : α)
    (hl : ∀ i, Subtype (l i) (l il)) (hr : ∀ i, Subtype (r i) (r ir))
    (out : Ty) :
    (∀ i, Subtype (pair (l i) (r i)) out) ↔ Subtype (pair (l il) (r ir)) out := by
  constructor
  · intro h
    have grouped : Subtype
      (pair (.union (l il) (l ir)) (.union (r il) (r ir))) out :=
      Common.subtype_trans ((CommonCanonicalShapes.pair_union_group _ _ _ _).2)
        ((union_le_iff _ _ _).mpr ⟨h il,h ir⟩)
    have left : Subtype (l il) (.union (l il) (l ir)) :=
      CommonBoundCoalescing.le_union_left _ _
    have right : Subtype (r ir) (.union (r il) (r ir)) :=
      CommonBoundCoalescing.le_union_right _ _
    exact Common.subtype_trans ((Common.common_pair_iff _ _ _ _).mpr ⟨left,right⟩) grouped
  · intro h i
    exact Common.subtype_trans ((Common.common_pair_iff _ _ _ _).mpr ⟨hl i,hr i⟩) h

/-- The exact upper type of a pair containing the rigid payload and its
negative occurrence in a shallow continuation input. All rows and the
continuation result are held fixed, as in the mixed-pair audit. -/
theorem payload_continuation_upper_iff (rin rout : Row) (result out : Ty) :
    (∀ a : Ty, Subtype (pair a (arrow a rin result rout)) out) ↔
      Subtype (pair .top (arrow .bottom rin result rout)) out := by
  apply independent_pair_extrema (fun a : Ty => a) (fun a => arrow a rin result rout)
    .top .bottom (fun a => subtype_top a) _ out
  intro a
  exact (Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr
    ⟨bottom_subtype _, Common.rowLe_refl _, Common.subtype_refl _, Common.rowLe_refl _⟩


/-- Eliminate three value witnesses when these are their only comparisons.
It does not discard side constraints; a syntactic validator must check the
occurrences before applying this rule under a scoped computation. -/
theorem pair_least_witness (a b out : Ty) :
    (∃ x y z : Ty, Subtype a x ∧ Subtype b y ∧ Subtype (pair x y) z ∧ Subtype z out) ↔
      Subtype (pair a b) out := by
  constructor
  · rintro ⟨x,y,z,hx,hy,hpair,hout⟩
    exact Common.subtype_trans ((Common.common_pair_iff _ _ _ _).mpr ⟨hx,hy⟩)
      (Common.subtype_trans hpair hout)
  · intro h
    exact ⟨a,b,pair a b,Common.subtype_refl _,Common.subtype_refl _,Common.subtype_refl _,h⟩

theorem payload_continuation_scoped_upper_iff (rin rout : Row) (result out : Ty) :
    (∀ a : Ty, ∃ x y z : Ty, Subtype a x ∧ Subtype (arrow a rin result rout) y ∧
      Subtype (pair x y) z ∧ Subtype z out) ↔
    Subtype (pair .top (arrow .bottom rin result rout)) out := by
  exact (forall_congr' (fun a : Ty => pair_least_witness a (arrow a rin result rout) out)).trans
    (payload_continuation_upper_iff rin rout result out)

end Yulang.I143.C678.PairVariance
