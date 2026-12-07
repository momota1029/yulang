import Yulang.I143RepeatedSpine687

namespace Yulang.I143.C687.SpineEnvelope
open Common (Ty Row Subtype rowLe)
open CommonFinite (ProbeAt ProducerLeAt producerLeAt_iff_probe)
open C681.Rectangles (T)
open C681.RankPackets (source_arrow)
open C681.UnboundedBundles (source_zero)
open C684.UniversalEnvelope (Bound)
open RepeatedSpine (chain family observe_chain bottom_chain_order)
open IndependentResult (write write_self)

variable {ι : Type}

theorem transfer_chain (B : Bound ι) (A : Ty) (F : List RepeatedSpine.Frame) (d r : Nat) (Q : T)
    (all : ∀ e, ProducerLeAt rowLe r (Common.observeTy d (chain A (B.value e) F)) Q) :
    ProducerLeAt rowLe r (Common.observeTy d (chain A B.upper F)) Q := by
  induction F generalizing d r Q with
  | nil => exact (B.transfer d r Q).2 all
  | cons f fs ih =>
    cases d with
    | zero => exact all (fun _ => .top)
    | succ d =>
      simp only [observe_chain] at all ⊢
      cases r with
      | zero =>
        have ready e := (source_zero _ _ _ _ _).mp (all e)
        apply (source_zero _ _ _ _ _).mpr
        exact ⟨(ready (fun _ => .top)).1,fun C mem => ih d 0 _ (fun e => (ready e).2 C mem)⟩
      | succ r =>
        have ready e := (source_arrow _ _ _ _ _ _).mp (all e)
        apply (source_arrow _ _ _ _ _ _).mpr
        exact ⟨(ready (fun _ => .top)).1,(ready (fun _ => .top)).2.1,
          fun C mem => ih d (r+1) _ (fun e => (ready e).2.2 C mem)⟩

def bound [DecidableEq ι] (j : ι) (F : List RepeatedSpine.Frame) (R : (ι → Ty) → Ty) (B : Bound ι)
    (chooses : ∀ e, R (write e j .top) = B.value e)
    (dominates : ∀ e, Subtype (R e) (B.value e)) : Bound ι where
  value e := family (e j) (R e) F
  lower := .bottom
  upper := chain .bottom B.upper F
  brackets e := by
    refine ⟨CommonEffectTypeNormalisation.bottom_subtype _,?_⟩
    have proj := ((Common.common_inter_is_meet _ _ (family (e j) (R e) F)).mp (Common.subtype_refl _)).2
    exact Common.subtype_trans proj (bottom_chain_order _ _ _ _ _
      (CommonEffectTypeNormalisation.bottom_subtype _)
      (Common.subtype_trans (dominates e) (B.brackets e).2))
  transfer d r Q := by
    constructor
    · intro all
      let e : ι → Ty := fun _ => .bottom
      apply (producerLeAt_iff_probe _ _ _).mpr
      intro env obs _
      exact (producerLeAt_iff_probe _ _ _).mp (all e) env obs
        ((CommonFinite.probeAt_inter _ _ _ _).mpr (Or.inl (CommonFinite.probeAt_bottom _ _)))
    · intro all
      apply transfer_chain B .bottom F d r Q
      intro e
      rw [← chooses e]
      apply RepeatedSpine.transfer (fun A => R (write e j A)) F d r Q
      intro A
      have p := all (write e j A)
      rwa [write_self] at p

theorem exact_upper [DecidableEq ι] (j : ι) (F : List RepeatedSpine.Frame)
    (R : (ι → Ty) → Ty) (B : Bound ι)
    (chooses : ∀ e, R (write e j .top) = B.value e)
    (dominates : ∀ e, Subtype (R e) (B.value e)) (Q : Ty) :
    (∀ e, Subtype (family (e j) (R e) F) Q) ↔ Subtype (chain .bottom B.upper F) Q :=
  (bound j F R B chooses dominates).upper_exact Q

end Yulang.I143.C687.SpineEnvelope
