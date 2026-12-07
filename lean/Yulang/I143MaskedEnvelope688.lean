import Yulang.I143ClosedGroundMenu688

/-! A guarded masking refinement of the finite adaptive comparison.
The sample is an actual valuation, not a synthetic combination of source
slots. In particular the two constructors require a genuinely independent
summand/factor. They never override a slot that also occurs in the template. -/
namespace Yulang.I143.C688.MaskedEnvelope
open Common (Ty Subtype rowLe)
open CommonFinite (ProducerLeAt producerLeAt_iff_probe producerLe_iff_probe)
open C681.Rectangles (T)
open C681.AdaptiveTags (tags next next_fresh)
open C679.NoFiniteProbes (tagged)
open PolarEnvelope (Compare Ordered)

structure Cert (ι : Type) (positive : Bool) where
  value : (ι → Ty) → Ty
  bound : Ty
  sample : Nat → ι → Ty
  ordered : ∀ e, Ordered positive (value e) bound
  transfer : ∀ d r (Q : T) j, j ∉ tags Q →
    Compare positive (Common.observeTy d (value (sample j))) Q r →
    Compare positive (Common.observeTy d bound) Q r

def ordinary (p : PolarEnvelope.Cert ι positive) : Cert ι positive :=
  ⟨p.value,p.bound,fun j _ => tagged j,p.ordered,p.transfer⟩

def orIndependent (p : Cert ι false) : Cert (ι ⊕ Unit) false where
  value v := .union (p.value (v ∘ Sum.inl)) (v (.inr ()))
  bound := p.bound
  sample j := Sum.elim (p.sample j) (fun _ => .bottom)
  ordered v := Common.subtype_trans (p.ordered (v ∘ Sum.inl))
    ((Common.common_union_is_join _ _ _).mp (Common.subtype_refl _)).1
  transfer d r Q j fresh test := by
    apply p.transfer d r Q j fresh
    apply (producerLeAt_iff_probe _ _ _).mpr
    intro e o yes
    apply (producerLeAt_iff_probe _ _ _).mp test e o
    exact (CommonFinite.probeAt_union _ _ _ _).mpr ⟨yes,CommonFinite.probeAt_bottom _ _⟩

theorem lower_complete (p : Cert ι false) (R : Ty) :
    (∀ v, Subtype R (p.value v)) ↔ Subtype R p.bound := by
  constructor
  · intro yes d
    let Q := Common.observeTy d R
    let j := next (tags Q)
    apply (producerLe_iff_probe _ _).mpr
    intro r
    exact (producerLeAt_iff_probe _ _ _).mp (p.transfer d r Q j (next_fresh _)
      ((producerLeAt_iff_probe _ _ _).mpr ((producerLe_iff_probe _ _).mp (yes (p.sample j) d) r)))
  · intro yes v
    exact Common.subtype_trans yes (p.ordered v)

theorem upper_complete (p : Cert ι true) (R : Ty) :
    (∀ v, Subtype (p.value v) R) ↔ Subtype p.bound R := by
  constructor
  · intro yes d
    let Q := Common.observeTy d R
    let j := next (tags Q)
    apply (producerLe_iff_probe _ _).mpr
    intro r
    exact (producerLeAt_iff_probe _ _ _).mp (p.transfer d r Q j (next_fresh _)
      ((producerLeAt_iff_probe _ _ _).mpr ((producerLe_iff_probe _ _).mp (yes (p.sample j) d) r)))
  · intro yes v
    exact Common.subtype_trans (p.ordered v) yes

def andIndependent (p : Cert ι true) : Cert (ι ⊕ Unit) true where
  value v := .inter (p.value (v ∘ Sum.inl)) (v (.inr ()))
  bound := p.bound
  sample j := Sum.elim (p.sample j) (fun _ => .top)
  ordered v := Common.subtype_trans
    ((Common.common_inter_is_meet _ _ _).mp (Common.subtype_refl _)).1 (p.ordered (v ∘ Sum.inl))
  transfer d r Q j fresh test := by
    apply p.transfer d r Q j fresh
    apply (producerLeAt_iff_probe _ _ _).mpr
    intro e o yes
    have both := (producerLeAt_iff_probe _ _ _).mp test e o yes
    rcases (CommonFinite.probeAt_inter _ _ _ _).mp both with obtained | wrong
    · exact obtained
    · change CommonFinite.ProbeAt rowLe r e (Common.observeTy d .top) o at wrong
      cases o <;> first | exact CommonFinite.probeAt_trivial _ _ |
        (rw [C685.ArrowShape.probe_eq] at wrong; cases d <;> contradiction)

end Yulang.I143.C688.MaskedEnvelope
