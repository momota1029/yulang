import Yulang.I143ProductDependentDecoder687

/-! The final checked entry of the cycle. This definition is separate from
the originally fixed outcome and from the intermediate comparison entries.
The certificate is computed on the resolved input alone. -/
namespace Yulang.I143.C687.FinalCheckedEntry
open Yulang.I142.C677 (Input Declarative)
open Yulang.I141.C675 (Outcome)
open CommonEffectRequestGeneration (Computation)
open PipelineImage (Image)

def checked (i : Input s) : Bool := CycleEntry.checked i || ProductDependentResume.check i

def run (i : Input s) : Outcome s :=
  if CheckedImage.covered i then C678.resume i else ProductDependentResume.run i

theorem lift (i : Input s) (out : Computation) (x : Image (ProductResume.run i) out) :
    Image (ProductDependentResume.run i) out :=
  PipelineImage.lift out (CertifiedCellResume.settled ProductResume.entry ProductDependentDecoder.decode i) x

theorem readback (i : Input s) (ad : i.Admissible) (cert : checked i = true) (out : Computation)
    (typed : Declarative i out) : Image (run i) out := by
  cases first : CheckedImage.covered i with
  | true => simpa only [run,first,ite_true,Image] using (CheckedImage.exact i ad first out).mp typed
  | false =>
    simp only [run,first,Bool.false_eq_true,ite_false]
    rcases Bool.or_eq_true_iff.mp cert with before | last
    · have later : CycleEntry.later i = true := by
        simpa only [CycleEntry.checked,first,Bool.false_or] using before
      exact lift i out (CycleEntry.later_readback i later out typed)
    · exact ProductDependentResume.readback i last out typed

theorem sound (i : Input s) (ad : i.Admissible) (out : Computation)
    (ret : Image (run i) out) : Declarative i out := by
  cases first : CheckedImage.covered i with
  | true => exact (CheckedImage.exact i ad first out).mpr (by simpa only [run,first,ite_true,Image] using ret)
  | false =>
    exact PipelineImage.sound ProductDependentResume.entry i ad out
      (by simpa only [run,first,Bool.false_eq_true,ite_false] using ret)

theorem exact (i : Input s) (ad : i.Admissible) (cert : checked i = true) (out : Computation) :
    Declarative i out ↔ Image (run i) out :=
  ⟨readback i ad cert out,sound i ad out⟩

theorem pending (i : Input s) (off : checked i = false) (f : C681.EnvelopeResume.F s)
    (h : run i = .deferred f) (out : Computation) :
    f.Holds (Core.PresenceGeneration.extend Empty.elim out) ↔ Declarative i out := by
  obtain ⟨early,_⟩ := Bool.or_eq_false_iff.mp ((Bool.or_eq_false_iff.mp off).1)
  simp only [run,early,Bool.false_eq_true,ite_false] at h
  exact ProductDependentResume.entry.pending i f h out

theorem no_alternative (i : Input s) (ad : i.Admissible) (cert : checked i = true)
    (empty : (run i).alternatives = []) : ¬ ∃ out, Declarative i out := by
  rintro ⟨out,typed⟩
  obtain ⟨a,mem,_,_,_⟩ := readback i ad cert out typed
  simp [empty] at mem

end Yulang.I143.C687.FinalCheckedEntry
