import Yulang.I143LetEta679
import Yulang.I143MultiRigidTrial679

/-! A separately named retry. It starts with the actual result of the
checked C679 resumer, which in turn starts with frozen infer. It only
re-expresses the original residual via an independently proved AST law.
If that retry does not produce checked alternatives, the original exact
residual is retained rather than classified as rejection. -/
namespace Yulang.I143.C679.LetEtaTrial

open Yulang.I142.C677 (Input Declarative)
open Yulang.I141.C675 (Outcome Alternative Resolved)
open CommonEffectFormula (Formula)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (extend)

variable {s : Nat}

def eligible (i : Input s) : Bool :=
  match i.body with
  | .handler _ _ _ _ (.letE _ (.var 0)) => true
  | _ => false

def resume (i : Input s) : Outcome s :=
  match MultiRigidTrial.resume i with
  | .deferred residual =>
    if eligible i then
      match MultiRigidTrial.resume (LetEta.input i) with
      | .inferred checked => .inferred checked
      | _ => .deferred residual
    else .deferred residual
  | ordinary => ordinary

theorem resume_sound (i : Input s) (ok : i.Admissible)
    (a : Alternative s) (member : a ∈ (resume i).alternatives)
    (rows : a.RParameters) (values : a.VParameters) :
    Declarative i (a.instantiate rows values) := by
  unfold resume at member
  cases step : MultiRigidTrial.resume i with
  | rejected => simp [step,Outcome.alternatives] at member
  | malformedDeclarations => simp [step,Outcome.alternatives] at member
  | inferred cs =>
    exact MultiRigidTrial.resume_sound i ok a (by simpa only [step] using member) rows values
  | deferred residual =>
    simp only [step] at member
    split at member
    · cases result : MultiRigidTrial.resume (LetEta.input i) with
      | rejected => simp [result,Outcome.alternatives] at member
      | malformedDeclarations => simp [result,Outcome.alternatives] at member
      | deferred _ => simp [result,Outcome.alternatives] at member
      | inferred cs =>
        exact (LetEta.input_exact i _).mp
          (MultiRigidTrial.resume_sound _ ((LetEta.input_admissible i).mpr ok) a
            (by simpa only [result] using member) rows values)
    · simp [Outcome.alternatives] at member

theorem pending_exact (i : Input s) (f : Formula s (Option Empty))
    (h : resume i = .deferred f) (out : Computation) :
    f.Holds (extend Empty.elim out) ↔ Declarative i out := by
  unfold resume at h
  cases step : MultiRigidTrial.resume i with
  | rejected => simp [step] at h
  | malformedDeclarations => simp [step] at h
  | inferred cs => simp [step] at h
  | deferred residual =>
    simp only [step] at h
    have same : residual = f := by
      split at h
      · cases result : MultiRigidTrial.resume (LetEta.input i) <;> simp_all
      · exact Outcome.deferred.inj h
    subst f
    exact MultiRigidTrial.pending_exact i residual step out

theorem checked_readback (i : Input s) (f : Formula s (Option Empty))
    (pending : MultiRigidTrial.resume i = .deferred f) (yes : eligible i = true)
    (valid : MultiRigidTrial.exactCheck (LetEta.input i) = true)
    (out : Computation) (typed : Declarative i out) :
    ∃ a ∈ (resume i).alternatives, ∃ (rows : a.RParameters) (values : a.VParameters),
      Common.CompEquivalent (a.instantiate rows values) out := by
  obtain ⟨a,member,rows,values,eq⟩ := MultiRigidTrial.checked_readback (LetEta.input i)
    valid out ((LetEta.input_exact i out).mpr typed)
  refine ⟨a,?_,rows,values,eq⟩
  unfold resume
  simp only [pending,yes,↓reduceIte]
  cases result : MultiRigidTrial.resume (LetEta.input i) <;>
    simp_all [Outcome.alternatives]

end Yulang.I143.C679.LetEtaTrial
