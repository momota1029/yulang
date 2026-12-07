import Yulang.I143VariantDecoder687

namespace Yulang.I143.C688.CrossUpper
open Yulang.I143.C687
open Common (Ty Row rowLe Subtype)
open CommonFinite (ProducerLeAt)
open C681.Rectangles (T)
open C684.UniversalEnvelope (Bound)
open C681.RankPackets (source_arrow)
open C681.UnboundedBundles (source_zero)

/- This proves only the needed upper-direction arrow propagation. Two
bounds on the same environment may share their free variables. -/
theorem upper_only {ι : Type} (A R : Bound ι) (ri ro : Row)
    (d r : Nat) (Q : T) :
    (∀ e, ProducerLeAt rowLe r (Common.observeTy d (Common.arrow (A.value e) ri (R.value e) ro)) Q) →
    ProducerLeAt rowLe r (Common.observeTy d (Common.arrow A.lower ri R.upper ro)) Q := by
  intro each
  cases d with
  | zero => exact each (fun _ => .top)
  | succ d =>
    change (∀ e, ProducerLeAt rowLe r
      (.arrow (Common.observeTy d (A.value e)) ri (Common.observeTy d (R.value e)) ro) Q) at each
    change ProducerLeAt rowLe r (.arrow (Common.observeTy d A.lower) ri (Common.observeTy d R.upper) ro) Q
    cases r with
    | zero =>
      have one e := (source_zero _ _ _ _ _).mp (each e)
      apply (source_zero _ _ _ _ _).mpr
      exact ⟨(one (fun _ => .top)).1,fun B mem => (R.transfer d 0 _).2 (fun e => (one e).2 B mem)⟩
    | succ r =>
      have one e := (source_arrow _ _ _ _ _ _).mp (each e)
      apply (source_arrow _ _ _ _ _ _).mpr
      exact ⟨(one (fun _ => .top)).1,
        fun B mem => (A.transfer d r _).1 (fun e => (one e).2.1 B mem),
        fun B mem => (R.transfer d (r+1) _).2 (fun e => (one e).2.2 B mem)⟩

theorem bounds {ι : Type} (A R : Bound ι) (ri ro : Row) (e : ι → Ty) :
    Subtype (Common.arrow (A.value e) ri (R.value e) ro) (Common.arrow A.lower ri R.upper ro) :=
  (Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr
    ⟨(A.brackets e).1,Common.rowLe_refl _,(R.brackets e).2,Common.rowLe_refl _⟩

open CommonFinite (producerLeAt_iff_probe)
open VariantDomain (Shape fill fn cell transfer)
open IndependentResult (write write_self)

structure Upper (ι : Type) where
  value : (ι → Ty) → Ty
  upper : Ty
  bound : ∀ e, Subtype (value e) upper
  exactUpper : ∀ d r (Q : T), (∀ e, ProducerLeAt rowLe r (Common.observeTy d (value e)) Q) →
    ProducerLeAt rowLe r (Common.observeTy d upper) Q

def splitArrow {ι : Type} (A R : Bound ι) (ri ro : Row) : Upper ι where
  value e := Common.arrow (A.value e) ri (R.value e) ro
  upper := Common.arrow A.lower ri R.upper ro
  bound := bounds A R ri ro
  exactUpper := upper_only A R ri ro

def outer {ι : Type} [DecidableEq ι] (j : ι) (B : (ι → Ty) → Shape) (R : (ι → Ty) → Ty)
    (dB : ∀ e a, B (write e j a) = B e)
    (dC : ∀ e, Subtype (R e) (R (write e j .top)))
    (ri ro : Row) (U : Upper ι)
    (value : ∀ e, U.value e = fn .bottom (B e) (R (write e j .top)) ri ro) :
    Bound ι where
  value e := cell (e j) (B e) (R e) ri ro
  lower := .bottom
  upper := U.upper
  brackets e := by
    refine ⟨CommonEffectTypeNormalisation.bottom_subtype _,?_⟩
    refine Common.subtype_trans (VariantDomain.bounds _ _ _ _ _) ?_
    have widened : Subtype (fn .bottom (B e) (R e) ri ro) (fn .bottom (B e) (R (write e j .top)) ri ro) :=
      (Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr
        ⟨Common.subtype_refl _,Common.rowLe_refl _,dC e,Common.rowLe_refl _⟩
    exact Common.subtype_trans widened (by rw [← value]; exact U.bound e)
  transfer d r Q := by
    constructor
    · intro all
      let e : ι → Ty := fun _ => .bottom
      apply (producerLeAt_iff_probe _ _ _).mpr
      intro q o _
      exact (producerLeAt_iff_probe _ _ _).mp (all e) q o
        ((CommonFinite.probeAt_inter _ _ _ _).mpr (Or.inl (CommonFinite.probeAt_bottom _ _)))
    · intro all
      apply U.exactUpper d r Q
      intro e
      rw [value]
      apply transfer (B e) (fun A => R (write e j A)) ri ro d r Q
      intro A
      have h := all (write e j A)
      rwa [write_self,dB] at h


end Yulang.I143.C688.CrossUpper

