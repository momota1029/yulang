import Yulang.I143ProductDecoder687

/-! A checked resolved-AST entry combining the direct, deferred, and added
recovery cases of this cycle. Unchecked inputs keep their actual fallback
outcome. Completeness is asserted only when its source-backed check passes. -/
namespace Yulang.I143.C687.CycleEntry
open Yulang.I142.C677 (Input Declarative)
open Yulang.I141.C675 (Outcome)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)
open PipelineImage (Image)
open ScopedPrincipality (Principal Up Covers)

def later (i : Input s) : Bool :=
  PipelineImage.check i || CompoundResume.check i || ProductResume.check i

def checked (i : Input s) : Bool := CheckedImage.covered i || later i

def run (i : Input s) : Outcome s :=
  if CheckedImage.covered i then C678.resume i else ProductResume.run i

theorem lift_negative (i : Input s) (out : Computation) (x : Image (NegativeResume.run i) out) :
    Image (CompoundResume.run i) out :=
  PipelineImage.lift out (CertifiedCellResume.settled NegativeResume.entry CompoundDecoder.decode i) x

theorem lift_compound (i : Input s) (out : Computation) (x : Image (CompoundResume.run i) out) :
    Image (ProductResume.run i) out :=
  PipelineImage.lift out (CertifiedCellResume.settled CompoundResume.entry ProductDecoder.decode i) x

theorem later_readback (i : Input s) (cert : later i = true) (out : Computation)
    (typed : Declarative i out) : Image (ProductResume.run i) out := by
  simp only [later,Bool.or_eq_true_iff] at cert
  rcases cert with (before | compound) | product
  · exact lift_compound i out (lift_negative i out (PipelineImage.readback i before out typed))
  · exact lift_compound i out (CompoundResume.readback i compound out typed)
  · exact ProductResume.readback i product out typed

theorem readback (i : Input s) (ad : i.Admissible) (cert : checked i = true) (out : Computation)
    (typed : Declarative i out) : Image (run i) out := by
  cases earlier : CheckedImage.covered i with
  | true =>
    simpa only [run,earlier,ite_true,Image] using (CheckedImage.exact i ad earlier out).mp typed
  | false =>
    have laterCheck : later i = true := by simpa only [checked,earlier,Bool.false_or] using cert
    simpa only [run,earlier,Bool.false_eq_true,ite_false] using later_readback i laterCheck out typed

theorem sound (i : Input s) (ad : i.Admissible) (out : Computation)
    (ret : Image (run i) out) : Declarative i out := by
  cases earlier : CheckedImage.covered i with
  | true =>
    exact (CheckedImage.exact i ad earlier out).mpr
      (by simpa only [run,earlier,ite_true,Image] using ret)
  | false =>
    exact PipelineImage.sound ProductResume.entry i ad out
      (by simpa only [run,earlier,Bool.false_eq_true,ite_false] using ret)

theorem exact (i : Input s) (ad : i.Admissible) (cert : checked i = true) (out : Computation) :
    Declarative i out ↔ Image (run i) out :=
  ⟨readback i ad cert out,sound i ad out⟩

theorem unchecked_fallback (i : Input s) (off : checked i = false) : run i = ProductResume.run i := by
  simp only [run,(Bool.or_eq_false_iff.mp off).1,Bool.false_eq_true,ite_false]

theorem inherits_early (i : Input s) (fast : CheckedImage.covered i = true) : run i = PipelineImage.run i :=
  by simp only [run,PipelineImage.run,fast,ite_true]

theorem principal_criterion (i : Input s) (ad : i.Admissible) (cert : checked i = true) :
    Principal i (run i) ↔ ∃ a ∈ (run i).alternatives, ∀ b ∈ (run i).alternatives, Covers a b := by
  have belongs (a : Yulang.I141.C675.Alternative s) (h : a ∈ (run i).alternatives)
      (r : a.RParameters) (v : a.VParameters) : Declarative i (a.instantiate r v) :=
    sound i ad _ ⟨a,h,r,v,⟨⟨Common.subtype_refl _,Common.subtype_refl _⟩,
      ⟨Common.rowLe_refl _,Common.rowLe_refl _⟩⟩⟩
  constructor
  · rintro ⟨a,mem,rep⟩
    exact ⟨a,mem,fun b m r v => (rep _).mp (belongs b m r v)⟩
  · rintro ⟨a,m,h⟩
    refine ⟨a,m,fun out => ⟨?_,?_⟩⟩
    · intro typed
      obtain ⟨b,hb,r,v,eq⟩ := readback i ad cert out typed
      exact ScopedPrincipality.up_mono (h b hb r v) ⟨eq.1.1,eq.2.1⟩
    · rintro ⟨r,v,up⟩
      exact Subsumption.declarative i _ _ (belongs a m r v) up

theorem retains_pending (i : Input s) (off : checked i = false)
    (f : C681.EnvelopeResume.F s) (h : run i = .deferred f) (out : Computation) :
    f.Holds (Core.PresenceGeneration.extend Empty.elim out) ↔ Declarative i out := by
  rw [unchecked_fallback i off] at h
  exact ProductResume.entry.pending i f h out

end Yulang.I143.C687.CycleEntry
