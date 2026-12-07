import Yulang.I143CheckedImage687

/-! A single receipt interface for all the C687 checked recovery cases.
The new entry is separate; the frozen entry and all intermediate entries
remain unchanged. A passing input-only check is not inferred from a
candidate output or from an assumed principal scheme. -/
namespace Yulang.I143.C687.PipelineImage
open Yulang.I142.C677 (Input Declarative)
open Yulang.I141.C675 (Outcome)
open CommonEffectRequestGeneration (Computation)
open C683.Pipeline (Entry)
open C681.EnvelopeResume (F)

def Image (o : Outcome s) (out : Computation) : Prop :=
  ∃ a ∈ o.alternatives, ∃ (rr : a.RParameters) (vv : a.VParameters),
    Common.CompEquivalent (a.instantiate rr vv) out

theorem lift {s : Nat} {start stop : Outcome s} (out : Computation)
    (fixed : (∀ f : F s, start ≠ .deferred f) → stop = start)
    (ex : Image start out) : Image stop out := by
  have no : ∀ f : F s, start ≠ .deferred f := by
    intro f h
    obtain ⟨a,mem,_,_,_⟩ := ex
    simp [h,Outcome.alternatives] at mem
  rw [fixed no]
  exact ex

def check (i : Input s) : Bool :=
  MixedResume.check i || TopCellResume.check i || SpineResume.check i ||
    LiteralCallReject.check i || NegativeResume.check i

theorem lift_mixed (i : Input s) (out : Computation) (x : Image (MixedResume.run i) out) :
    Image (TopCellResume.run i) out :=
  lift out (CertifiedCellResume.settled MixedResume.entry TopCellDecoder.decode i) x

theorem lift_top (i : Input s) (out : Computation) (x : Image (TopCellResume.run i) out) :
    Image (SpineResume.run i) out :=
  lift out (CertifiedCellResume.settled TopCellResume.entry RepeatedSpineDecoder.decode i) x

theorem lift_spine (i : Input s) (out : Computation) (x : Image (SpineResume.run i) out) :
    Image (LiteralCallReject.run i) out :=
  lift out (LiteralCallReject.deferred_only SpineResume.entry i) x

theorem lift_literal (i : Input s) (out : Computation) (x : Image (LiteralCallReject.run i) out) :
    Image (NegativeResume.run i) out :=
  lift out (CertifiedCellResume.settled LiteralCallReject.entry NegativeDecoder.decode i) x

theorem readback (i : Input s) (cert : check i = true) (out : Computation)
    (typed : Declarative i out) : Image (NegativeResume.run i) out := by
  simp only [check,Bool.or_eq_true_iff] at cert
  rcases cert with ((((mixed | top) | spine) | literal) | neg)
  · exact lift_literal i out (lift_spine i out (lift_top i out (lift_mixed i out
      (MixedResume.readback i mixed out typed))))
  · exact lift_literal i out (lift_spine i out (lift_top i out
      (TopCellResume.readback i top out typed)))
  · exact lift_literal i out (lift_spine i out (SpineResume.readback i spine out typed))
  · exact False.elim (LiteralCallReject.check_exact_negative i literal ⟨out,typed⟩)
  · exact NegativeResume.readback i neg out typed

theorem sound (p : Entry) (i : Input s) (ad : i.Admissible) (out : Computation)
    (ret : Image (p.base i) out) : Declarative i out := by
  obtain ⟨a,mem,rr,vv,eq⟩ := ret
  exact (Subsumption.equivalent i _ out eq).mp (p.sound i ad a mem rr vv)

theorem exact (i : Input s) (ad : i.Admissible) (cert : check i = true) (out : Computation) :
    Declarative i out ↔ Image (NegativeResume.run i) out :=
  ⟨readback i cert out, sound NegativeResume.entry i ad out⟩

def covered (i : Input s) : Bool := CheckedImage.covered i || check i

def run (i : Input s) : Outcome s :=
  if CheckedImage.covered i then C678.resume i else NegativeResume.run i

theorem complete_checked (i : Input s) (ad : i.Admissible) (cert : covered i = true)
    (out : Computation) : Declarative i out ↔ Image (run i) out := by
  cases early : CheckedImage.covered i with
  | true =>
    simpa only [run,early,ite_true,Image] using CheckedImage.exact i ad early out
  | false =>
    have late : check i = true := by simpa only [covered,early,Bool.false_or] using cert
    simpa only [run,early,Bool.false_eq_true,ite_false] using exact i ad late out

theorem sound_unchecked (i : Input s) (ad : i.Admissible) (out : Computation)
    (ret : Image (run i) out) : Declarative i out := by
  cases early : CheckedImage.covered i with
  | true => exact (complete_checked i ad (by simp only [covered,early,Bool.true_or]) out).mpr ret
  | false =>
    exact sound NegativeResume.entry i ad out (by simpa only [run,early,Bool.false_eq_true,ite_false] using ret)

theorem untouched_outside_check (i : Input s) (off : covered i = false) :
    run i = NegativeResume.run i := by
  have h := (Bool.or_eq_false_iff.mp off).1
  simp only [run,h,Bool.false_eq_true,ite_false]

theorem no_results_only_if_untypable_on_check (i : Input s) (ad : i.Admissible) (on : covered i = true)
    (h : (run i).alternatives = []) : ¬ ∃ out, Declarative i out := by
  rintro ⟨out,typed⟩
  obtain ⟨a,mem,_,_,_⟩ := (complete_checked i ad on out).mp typed
  simp [h] at mem

end Yulang.I143.C687.PipelineImage
