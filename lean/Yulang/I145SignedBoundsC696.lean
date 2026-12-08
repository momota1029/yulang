import Yulang.I145SyntacticFragmentC696
import Yulang.I144ObservedProductCoverC694

namespace Yulang.I145.C696
open Yulang.I144
open C694.ProductCover (evalAt)
open Common (Ty Subtype)
open CommonEffectRequestGeneration (localEnv)
open Core.PresenceGeneration (TyTerm RowTerm)

def OrderBy (sig : Fin n → Signs) (v w : Fin n → Ty) : Prop :=
  ∀ j, ((sig j).pos = true → Subtype (v j) (w j)) ∧
      ((sig j).neg = true → Subtype (w j) (v j))

theorem order_join_left {f g : Fin n → Signs} {v w : Fin n → Ty}
    (order : OrderBy (fun j => (f j).join (g j)) v w) : OrderBy f v w :=
  fun j => ⟨fun h => (order j).1 (Bool.or_eq_true_iff.mpr (.inl h)),
    fun h => (order j).2 (Bool.or_eq_true_iff.mpr (.inl h))⟩

theorem order_join_right {f g : Fin n → Signs} {v w : Fin n → Ty}
    (order : OrderBy (fun j => (f j).join (g j)) v w) : OrderBy g v w :=
  fun j => ⟨fun h => (order j).1 (Bool.or_eq_true_iff.mpr (.inr h)),
    fun h => (order j).2 (Bool.or_eq_true_iff.mpr (.inr h))⟩

theorem order_flip {f : Fin n → Signs} {v w : Fin n → Ty}
    (h : OrderBy (fun j => (f j).flip) v w) : OrderBy f w v :=
  fun j => ⟨(h j).2,(h j).1⟩

theorem local_row_independent (r : RowTerm (Empty ⊕ Fin n)) (v w : Fin n → Ty) :
    r.eval Common.model (localEnv Empty.elim v) = r.eval Common.model (localEnv Empty.elim w) := by
  induction r with
  | var i => cases i with
    | inl e => exact e.elim
    | inr _ => rfl
  | empty => rfl
  | join a b ha hb => simp only [RowTerm.eval,ha,hb]

theorem signed_type_monotonicity (t : TyTerm (Empty ⊕ Fin n)) (v w : Fin n → Ty)
    (order : OrderBy (fun j => writtenSigns j t) v w) :
    Subtype (evalAt t v) (evalAt t w) := by
  induction t generalizing v w with
  | var j =>
    cases j with
    | inl h => exact h.elim
    | inr j =>
      exact (order j).1 (by simp [writtenSigns,Signs.plus])
  | pair a b ha hb =>
    exact (Common.common_pair_iff _ _ _ _).mpr
      ⟨ha v w (order_join_left order),hb v w (order_join_right order)⟩
  | variant j a ha =>
    exact (Common.common_variant_iff _ _ _).mpr (ha v w order)
  | record j a b ha hb =>
    exact Common.common_record_mono j (ha v w (order_join_left order)) (hb v w (order_join_right order))
  | required j a ha =>
    exact Common.common_record_mono j (ha v w order) (Common.subtype_refl _)
  | recordDefault j a b ha hb =>
    exact Common.common_default_mono j (ha v w (order_join_left order)) (hb v w (order_join_right order))
  | union a b ha hb =>
    exact Common.common_union_mono (ha v w (order_join_left order)) (hb v w (order_join_right order))
  | inter a b ha hb =>
    exact Common.common_inter_mono (ha v w (order_join_left order)) (hb v w (order_join_right order))
  | arrow a ar b br ha hb =>
    refine (Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr ⟨?_,?_,?_,?_⟩
    · exact ha w v (order_flip (order_join_left order))
    · exact fun k h => local_row_independent ar w v ▸ h
    · exact hb v w (order_join_right order)
    · exact fun k h => local_row_independent br v w ▸ h
  | _ => exact Common.subtype_refl _

def actualExtreme (sig : Fin n → Signs) (j : Fin n) : Ty :=
  if (sig j).pos then .top else .bottom

theorem actual_extreme_order (sig : Fin n → Signs) (one : ∀ j, (sig j).oneSided = true)
    (v : Fin n → Ty) :
    OrderBy sig v (actualExtreme sig) := by
  intro j
  constructor
  · intro yes
    simp only [actualExtreme,yes,ite_true]
    exact CommonEffectTypeNormalisation.subtype_top _
  · intro yes
    have no : (sig j).pos = false := by
      have := one j
      simpa [Signs.oneSided,yes] using this
    simp only [actualExtreme,no,Bool.false_eq_true,ite_false]
    exact CommonEffectTypeNormalisation.bottom_subtype _

theorem one_sided_bound (t : TyTerm (Empty ⊕ Fin n))
    (one : ∀ j, (writtenSigns j t).oneSided = true) (target : Ty) :
    (∀ x, Subtype (evalAt t x) target) ↔
      Subtype (evalAt t (actualExtreme (fun j => writtenSigns j t))) target := by
  constructor
  · exact fun h => h _
  · intro yes x
    exact Common.subtype_trans (signed_type_monotonicity t _ _
      (actual_extreme_order _ one x)) yes

theorem shared_extreme (input output : TyTerm (Empty ⊕ Fin n))
    (paired : ∀ j, ((writtenSigns j input).join (writtenSigns j output)).oneSided = true)
    (u v : Ty) :
    (∀ x, Subtype (evalAt input x) u ∧ Subtype (evalAt output x) v) ↔
      let one := actualExtreme (fun j => (writtenSigns j input).join (writtenSigns j output))
      Subtype (evalAt input one) u ∧ Subtype (evalAt output one) v := by
  constructor
  · exact fun h => h _
  · rintro ⟨a,b⟩ x
    let edge := actual_extreme_order _ paired x
    exact ⟨Common.subtype_trans (signed_type_monotonicity input _ _ (order_join_left edge)) a,
      Common.subtype_trans (signed_type_monotonicity output _ _ (order_join_right edge)) b⟩

end Yulang.I145.C696
