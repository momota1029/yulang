import Yulang.I143CheckedFinal688
import Yulang.I143MaskedResume688

/-! The final adapter preserves all settled earlier results and only
adds a checked branch to previously deferred inputs. The explicit scope
premise remains part of the theorem; this is not the frozen universal
completeness or general symbolic principality statement. -/
namespace Yulang.I143.C688.CheckedMasked
open Yulang.I143.C687
open Yulang.I142.C677 (Input Declarative)
open Yulang.I141.C675 (Outcome)
open CommonEffectRequestGeneration (Computation)
open PipelineImage (Image)
open ScopedPrincipality (Principal Covers)

def covered (i : Input s) : Bool := CheckedFinal.covered i || MaskedResume.checkActive i

def run (i : Input s) : Outcome s :=
  if CheckedImage.covered i then C678.resume i else MaskedResume.runActive i

theorem lifts (i : Input s) (out : Computation) (h : Image (DiagonalResume.runActive i) out) :
    Image (MaskedResume.runActive i) out :=
  PipelineImage.lift out
    (C684.UpperResume.passthrough DiagonalResume.active (MaskedResume.upper MaskedResume.decode) i) h

theorem readback (i : Input s) (ad : i.Admissible) (ok : covered i = true) (out : Computation)
    (h : Declarative i out) : Image (run i) out := by
  cases early : CheckedImage.covered i with
  | true => simpa only [run,early,ite_true,Image] using (CheckedImage.exact i ad early out).mp h
  | false =>
    simp only [run,early,Bool.false_eq_true,ite_false]
    rcases Bool.or_eq_true_iff.mp ok with prior | current
    · have old := CheckedFinal.readback i ad prior out h
      exact lifts i out (by simpa only [CheckedFinal.run,early,Bool.false_eq_true,ite_false] using old)
    · exact MaskedResume.readActive i current out h

theorem sound (i : Input s) (ad : i.Admissible) (out : Computation) (h : Image (run i) out) :
    Declarative i out := by
  cases early : CheckedImage.covered i with
  | true => exact (CheckedImage.exact i ad early out).mpr (by simpa only [run,early,ite_true,Image] using h)
  | false => exact PipelineImage.sound MaskedResume.active i ad out (by
      simpa only [run,early,Bool.false_eq_true,ite_false] using h)

theorem exact (i : Input s) (ad : i.Admissible) (ok : covered i = true) (out : Computation) :
    Declarative i out ↔ Image (run i) out :=
  ⟨readback i ad ok out,sound i ad out⟩

theorem retains_pending (i : Input s) (off : covered i = false) (f : C681.EnvelopeResume.F s)
    (h : run i = .deferred f) (out : Computation) :
    f.Holds (Core.PresenceGeneration.extend Empty.elim out) ↔ Declarative i out := by
  have old := (Bool.or_eq_false_iff.mp off).1
  have prev := (Bool.or_eq_false_iff.mp old).1
  have c := (Bool.or_eq_false_iff.mp prev).1
  simp only [run,c,Bool.false_eq_true,ite_false] at h
  exact MaskedResume.active.pending i f h out

theorem principal_criterion (i : Input s) (ad : i.Admissible) (ok : covered i = true) :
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

end Yulang.I143.C688.CheckedMasked
