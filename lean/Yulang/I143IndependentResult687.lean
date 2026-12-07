import Yulang.I143MixedFamilyLimits687

/-! Correlated domain/own-cell variable, independent result family.
The result's signed row snapshot remains fixed when the local varies. -/
namespace Yulang.I143.C687.IndependentResult
open Common (Ty Row Subtype rowLe)
open CommonFinite (ProbeAt ProducerLeAt producerLeAt_iff_probe)
open C681.Rectangles (T)
open C681.RankPackets (high source_arrow)
open C681.UnboundedBundles (source_zero)
open C684.UniversalEnvelope (Bound)
open FreshVariantBound (cell upper observe_cell observe_upper)

variable {ι : Type}

def write [DecidableEq ι] (e : ι → Ty) (i : ι) (A : Ty) : ι → Ty :=
  fun j => if j = i then A else e j

theorem write_self [DecidableEq ι] (e : ι → Ty) (i : ι) (A : Ty) : write e i A i = A := by
  simp [write]

theorem write_away [DecidableEq ι] (e : ι → Ty) (i j : ι) (h : j ≠ i) (A : Ty) :
    write e i A j = e j := by simp [write,h]

def unused [DecidableEq ι] (i : ι) (B : Bound ι) : Prop :=
  ∀ e A, B.value (write e i A) = B.value e

theorem upper_mono (B C : Ty) (ri ro : Row) (b : Subtype B C) :
    Subtype (upper B ri ro) (upper C ri ro) :=
  (Common.common_arrow_iff .bottom .bottom B C ri ri ro ro).mpr
    ⟨Common.subtype_refl _,Common.rowLe_refl _,b,Common.rowLe_refl _⟩

theorem transfer_arrow (B : Bound ι) (i o : Row) (d r : Nat) (Q : T)
    (p : ∀ e, ProducerLeAt rowLe r (Common.observeTy d (upper (B.value e) i o)) Q) :
    ProducerLeAt rowLe r (Common.observeTy d (upper B.upper i o)) Q := by
  cases d with
  | zero => exact p (fun _ => .top)
  | succ d =>
    simp only [observe_upper] at p ⊢
    cases r with
    | zero =>
      have all e := (source_zero _ _ _ _ _).mp (p e)
      apply (source_zero _ _ _ _ _).mpr
      exact ⟨(all (fun _ => .top)).1,fun C mem =>
        (B.transfer d 0 _).2 (fun e => (all e).2 C mem)⟩
    | succ r =>
      have all e := (source_arrow _ _ _ _ _ _).mp (p e)
      apply (source_arrow _ _ _ _ _ _).mpr
      exact ⟨(all (fun _ => .top)).1,(all (fun _ => .top)).2.1,fun C mem =>
        (B.transfer d (r+1) _).2 (fun e => (all e).2.2 C mem)⟩

def bound [DecidableEq ι] (j : ι) (B : Bound ι) (separate : unused j B) (ri ro : Row) : Bound ι where
  value e := cell (e j) (B.value e) ri ro
  lower := .bottom
  upper := upper B.upper ri ro
  brackets e := ⟨CommonEffectTypeNormalisation.bottom_subtype _,
    Common.subtype_trans (FreshVariantBound.brackets _ _ _ _) (upper_mono _ _ _ _ (B.brackets e).2)⟩
  transfer d r Q := by
    constructor
    · intro all
      let e : ι → Ty := fun _ => .bottom
      apply (producerLeAt_iff_probe _ _ _).mpr
      intro q o _
      exact (producerLeAt_iff_probe _ _ _).mp (all e) q o
        ((CommonFinite.probeAt_inter _ _ _ _).mpr (Or.inl (CommonFinite.probeAt_bottom _ _)))
    · intro all
      apply transfer_arrow B ri ro d r Q
      intro e
      apply FreshVariantBound.transfer (B.value e) ri ro d r Q
      intro A
      have take := all (write e j A)
      rwa [write_self,separate e A] at take

theorem exact_hi [DecidableEq ι] (j : ι) (B : Bound ι) (separate : unused j B) (i o : Row) (Q : Ty) :
    (∀ e, Subtype (cell (e j) (B.value e) i o) Q) ↔ Subtype (upper B.upper i o) Q :=
  (bound j B separate i o).upper_exact Q

def localBound (j : Fin n) : Bound (Fin n) :=
  BoundDummy j
where
  BoundDummy (j : Fin n) : Bound (Fin n) :=
    C684.UniversalEnvelope.attained (fun e => e j) (fun _ => .bottom) (fun _ => .top)
      (fun _ => ⟨CommonEffectTypeNormalisation.bottom_subtype _,CommonEffectTypeNormalisation.subtype_top _⟩)

theorem local_unused (i j : Fin n) (disjoint : j ≠ i) : unused i (localBound j) :=
  fun e A => write_away e i j disjoint A

end Yulang.I143.C687.IndependentResult
