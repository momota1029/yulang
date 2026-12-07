import Yulang.I143LetEtaTrial679
import Yulang.I143PurePairTrial679
import Yulang.I143CertifiedRigid679

/-! A single entry for the two certified re-expressions. Eligibility is
determined only by resolved source syntax. Both branches begin with
the actual same C679 result and preserve any residual they cannot close.
No new inference claim is fixed in this module. -/
namespace Yulang.I143.C679.Combined
open Yulang.I142.C677 (Input Declarative)
open Yulang.I141.C675 (Alternative Outcome)
open CommonEffectRequestGeneration (Computation)
open CommonEffectFormula (Formula)
open Core.PresenceGeneration (extend)

variable {s : Nat}

def resume (i : Input s) : Outcome s :=
  if PurePairLet.eligible i then PurePairTrial.resume i else LetEtaTrial.resume i

theorem resume_sound (i : Input s) (ok : i.Admissible)
    (a : Alternative s) (member : a ∈ (resume i).alternatives)
    (rows : a.RParameters) (values : a.VParameters) :
    Declarative i (a.instantiate rows values) := by
  unfold resume at member
  split at member
  · exact PurePairTrial.resume_sound i ok a member rows values
  · exact LetEtaTrial.resume_sound i ok a member rows values

theorem pending_exact (i : Input s) (f : Formula s (Option Empty))
    (pending : resume i = .deferred f) (out : Computation) :
    f.Holds (extend Empty.elim out) ↔ Declarative i out := by
  unfold resume at pending
  split at pending
  · exact PurePairTrial.pending_exact i f pending out
  · exact LetEtaTrial.pending_exact i f pending out

theorem checked_readback (i : Input s) (f : Formula s (Option Empty))
    (pending : MultiRigidTrial.resume i = .deferred f)
    (route :
      (PurePairLet.eligible i = true ∧ MultiRigidTrial.exactCheck (PurePairLet.input i) = true) ∨
      (PurePairLet.eligible i = false ∧ LetEtaTrial.eligible i = true ∧
        MultiRigidTrial.exactCheck (LetEta.input i) = true))
    (out : Computation) (typed : Declarative i out) :
    ∃ a ∈ (resume i).alternatives, ∃ (rows : a.RParameters) (values : a.VParameters),
      Common.CompEquivalent (a.instantiate rows values) out := by
  rcases route with ⟨choose,done⟩ | ⟨skip,choose,done⟩
  · simpa only [resume,choose,↓reduceIte] using
      PurePairTrial.checked_readback i f pending choose done out typed
  · simpa only [resume,skip,Bool.false_eq_true,↓reduceIte] using
      LetEtaTrial.checked_readback i f pending choose done out typed

end Yulang.I143.C679.Combined
