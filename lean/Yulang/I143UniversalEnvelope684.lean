import Yulang.I143OptionalResume684

/-! Finite-rank universal bounds do not assert a single-test criterion. -/
namespace Yulang.I143.C684.UniversalEnvelope

open Common (Ty Row Subtype rowLe)
open CommonFinite (ProducerLeAt producerLeAt_iff_probe producerLe_iff_probe)
open C681.Rectangles (T branches)
open C681.AdaptiveTags (tags next next_fresh)
open C679.NoFiniteProbes (tagged)
open C682.ModularEnvelope (Envelope)

structure Bound (ι : Type) where
  value : (ι → Ty) → Ty
  lower : Ty
  upper : Ty
  brackets : ∀ e, Subtype lower (value e) ∧ Subtype (value e) upper
  transfer : ∀ d r (Q : T),
    ((∀ e, ProducerLeAt rowLe r Q (Common.observeTy d (value e))) →
      ProducerLeAt rowLe r Q (Common.observeTy d lower)) ∧
    ((∀ e, ProducerLeAt rowLe r (Common.observeTy d (value e)) Q) →
      ProducerLeAt rowLe r (Common.observeTy d upper) Q)

variable {ι : Type}

def fromTag (p : Envelope ι) : Bound ι where
  value := p.value
  lower := p.lower
  upper := p.upper
  brackets := p.brackets
  transfer d r Q :=
    let i := next (tags Q)
    let cert := p.transfer d r Q i (next_fresh _)
    ⟨fun h => cert.1 (h (fun _ => tagged i)),fun h => cert.2 (h (fun _ => tagged i))⟩

def attained (value : (ι → Ty) → Ty) (lo hi : ι → Ty)
    (brackets : ∀ e, Subtype (value lo) (value e) ∧ Subtype (value e) (value hi)) : Bound ι where
  value := value
  lower := value lo
  upper := value hi
  brackets := brackets
  transfer _ _ _ := ⟨fun h => h lo,fun h => h hi⟩

theorem Bound.lower_exact (a : Bound ι) (q : Ty) :
    (∀ e, Subtype q (a.value e)) ↔ Subtype q a.lower := by
  constructor
  · intro all d
    apply (producerLe_iff_probe _ _).mpr
    intro r
    exact (producerLeAt_iff_probe _ _ _).mp ((a.transfer d r (Common.observeTy d q)).1
      (fun e => (producerLeAt_iff_probe _ _ _).mpr ((producerLe_iff_probe _ _).mp (all e d) r)))
  · intro h e
    exact Common.subtype_trans h (a.brackets e).1

theorem Bound.upper_exact (a : Bound ι) (q : Ty) :
    (∀ e, Subtype (a.value e) q) ↔ Subtype a.upper q := by
  constructor
  · intro all d
    apply (producerLe_iff_probe _ _).mpr
    intro r
    exact (producerLeAt_iff_probe _ _ _).mp ((a.transfer d r (Common.observeTy d q)).2
      (fun e => (producerLeAt_iff_probe _ _ _).mpr ((producerLe_iff_probe _ _).mp (all e d) r)))
  · intro h e
    exact Common.subtype_trans (a.brackets e).2 h

private theorem trans_at {A B C : T} {r : Nat}
    (ab : ProducerLeAt rowLe r A B) (bc : ProducerLeAt rowLe r B C) : ProducerLeAt rowLe r A C :=
  (producerLeAt_iff_probe _ _ _).mpr (fun e o h =>
    (producerLeAt_iff_probe _ _ _).mp ab e o ((producerLeAt_iff_probe _ _ _).mp bc e o h))

def transport (p : Bound ι) (v : (ι → Ty) → Ty)
    (body : ∀ e, Common.Equivalent (v e) (p.value e)) : Bound ι where
  value := v
  lower := p.lower
  upper := p.upper
  brackets e := ⟨Common.subtype_trans (p.brackets e).1 (body e).2,
    Common.subtype_trans (body e).1 (p.brackets e).2⟩
  transfer d r Q := ⟨
    fun h => (p.transfer d r Q).1 (fun e => trans_at (h e) ((body e).1 d r)),
    fun h => (p.transfer d r Q).2 (fun e => trans_at ((body e).2 d r) (h e))⟩

end Yulang.I143.C684.UniversalEnvelope
