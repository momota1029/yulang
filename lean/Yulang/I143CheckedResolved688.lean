import Yulang.I143FactoredResume688

/-! Actual-stage readback for the confirmed C688 scopes. Every later
adapter passes through an outcome which already has an alternative.
The frozen I-143 statement is not changed, and unconfirmed residuals
do not get promoted to returned alternatives. -/
namespace Yulang.I143.C688.CheckedResolved
open Yulang.I143.C687
open Yulang.I142.C677 (Input Declarative)
open Yulang.I141.C675 (Outcome)
open CommonEffectRequestGeneration (Computation)
open PipelineImage (Image)
open ScopedPrincipality (Principal Covers)
open C681.EnvelopeResume (F)

def later (i : Input s) : Bool :=
  (VariantPathResume.check i || CrossDecoder.check i || AdaptiveMeet.check i ||
     PolarMeet.check i || HeadedDecoder.check i ||
     StrongFieldResume.checkActive i || FactoredResume.checkActive i) || CycleEntry.later i

def checked (i : Input s) : Bool := CheckedImage.covered i || later i

def run (i : Input s) : Outcome s :=
  if CheckedImage.covered i then C678.resume i else FactoredResume.runActive i

theorem from_prod (i : Input s) (out : Computation) (x : Image (ProductDependentResume.run i) out) :
    Image (VariantPathResume.run i) out :=
  PipelineImage.lift out
    (CertifiedCellResume.settled ProductDependentResume.entry VariantPathDecoder.decode i) x

theorem from_variant (i : Input s) (out : Computation) (x : Image (VariantPathResume.run i) out) :
    Image (CrossDecoder.run i) out :=
  PipelineImage.lift out (CertifiedCellResume.settled VariantPathResume.entry CrossDecoder.decode i) x

theorem from_cross (i : Input s) (out : Computation) (x : Image (CrossDecoder.run i) out) :
    Image (AdaptiveMeet.run i) out :=
  PipelineImage.lift out (CertifiedCellResume.settled CrossDecoder.entry AdaptiveMeet.decode i) x

theorem from_adaptive (i : Input s) (out : Computation) (x : Image (AdaptiveMeet.run i) out) :
    Image (PolarMeet.run i) out :=
  PipelineImage.lift out (CertifiedCellResume.settled AdaptiveMeet.entry PolarMeet.decode i) x

theorem from_polar (i : Input s) (out : Computation) (x : Image (PolarMeet.run i) out) :
    Image (HeadedDecoder.run i) out :=
  PipelineImage.lift out (CertifiedCellResume.settled PolarMeet.entry HeadedDecoder.decode i) x

theorem from_headed (i : Input s) (out : Computation) (x : Image (HeadedDecoder.run i) out) :
    Image (StrongFieldResume.runActive i) out :=
  PipelineImage.lift out (C684.UpperResume.passthrough HeadedDecoder.entry
    (StrongFieldResume.upper HeadedDecoder.decode) i) x

theorem from_strong (i : Input s) (out : Computation) (x : Image (StrongFieldResume.runActive i) out) :
    Image (FactoredResume.runActive i) out :=
  PipelineImage.lift out (C684.UpperResume.passthrough StrongFieldResume.active
    (FactoredResume.upper FactoredField.decode) i) x

theorem later_readback (i : Input s) (ok : later i = true) (out : Computation) (h : Declarative i out) :
    Image (FactoredResume.runActive i) out := by
  simp only [later,Bool.or_eq_true_iff] at ok
  rcases ok with ( (((((var | cross) | adaptive) | polar) | headed) | strong) | factored) | c687
  · exact from_strong i out (from_headed i out (from_polar i out (from_adaptive i out
      (from_cross i out (from_variant i out (VariantPathResume.readback i var out h))))))
  · exact from_strong i out (from_headed i out (from_polar i out (from_adaptive i out
      (from_cross i out (CrossDecoder.readback i cross out h)))))
  · exact from_strong i out (from_headed i out (from_polar i out (from_adaptive i out
      (AdaptiveMeet.readback i adaptive out h))))
  · exact from_strong i out (from_headed i out (from_polar i out (PolarMeet.readback i polar out h)))
  · exact from_strong i out (from_headed i out (HeadedDecoder.readback i headed out h))
  · exact from_strong i out (StrongFieldResume.readActive i strong out h)
  · exact FactoredResume.readActive i factored out h
  · exact from_strong i out (from_headed i out (from_polar i out (from_adaptive i out
      (from_cross i out (from_variant i out (from_prod i out (FinalCheckedEntry.lift i out
        (CycleEntry.later_readback i c687 out h))))))))

theorem readback (i : Input s) (ad : i.Admissible) (ok : checked i = true) (out : Computation)
    (h : Declarative i out) : Image (run i) out := by
  cases early : CheckedImage.covered i with
  | true => simpa only [run,early,ite_true,Image] using (CheckedImage.exact i ad early out).mp h
  | false =>
    have late : later i = true := by simpa only [checked,early,Bool.false_or] using ok
    simpa only [run,early,Bool.false_eq_true,ite_false] using later_readback i late out h

theorem sound (i : Input s) (ad : i.Admissible) (out : Computation)
    (h : Image (run i) out) : Declarative i out := by
  cases early : CheckedImage.covered i with
  | true =>
    exact (CheckedImage.exact i ad early out).mpr (by simpa only [run,early,ite_true,Image] using h)
  | false =>
    exact PipelineImage.sound FactoredResume.active i ad out (by simpa only [run,early,Bool.false_eq_true,ite_false] using h)

theorem exact (i : Input s) (ad : i.Admissible) (ok : checked i = true) (out : Computation) :
    Declarative i out ↔ Image (run i) out := ⟨readback i ad ok out,sound i ad out⟩

theorem retains_pending (i : Input s) (off : checked i = false) (f : F s)
    (held : run i = .deferred f) (out : Computation) :
    f.Holds (Core.PresenceGeneration.extend Empty.elim out) ↔ Declarative i out := by
  have first := (Bool.or_eq_false_iff.mp off).1
  simp only [run,first,Bool.false_eq_true,ite_false] at held
  exact FactoredResume.active.pending i f held out

theorem single_scheme (i : Input s) (ad : i.Admissible) (ok : checked i = true) :
    Principal i (run i) ↔
      ∃ a ∈ (run i).alternatives, ∀ b ∈ (run i).alternatives, Covers a b := by
  have inside (b : Yulang.I141.C675.Alternative s) (h : b ∈ (run i).alternatives)
      (r : b.RParameters) (v : b.VParameters) : Declarative i (b.instantiate r v) :=
    sound i ad _ ⟨b,h,r,v,⟨⟨Common.subtype_refl _,Common.subtype_refl _⟩,
      ⟨Common.rowLe_refl _,Common.rowLe_refl _⟩⟩⟩
  constructor
  · rintro ⟨a,mem,h⟩
    exact ⟨a,mem,fun b mb r v => (h _).mp (inside b mb r v)⟩
  · rintro ⟨a,mem,h⟩
    refine ⟨a,mem,fun out => ⟨?_,?_⟩⟩
    · intro p
      obtain ⟨b,mb,r,v,eq⟩ := readback i ad ok out p
      exact ScopedPrincipality.up_mono (h b mb r v) ⟨eq.1.1,eq.2.1⟩
    · rintro ⟨r,v,sub⟩
      exact Subsumption.declarative i _ _ (inside a mem r v) sub

end Yulang.I143.C688.CheckedResolved
