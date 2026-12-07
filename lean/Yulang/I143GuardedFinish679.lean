import Yulang.I143CertifiedRigid679

/-! A narrower completion policy for a previously *deferred* input.
An exact normalization alone is not a proof that an empty solver result
rejects the source. Require a certified exact readback path for every
compacted clause; otherwise keep the same residual and no alternatives. -/
namespace Yulang.I143.C679.GuardedFinish
open Yulang.I142.C677 (Input Declarative infer)
open Yulang.I141.C675 (Alternative Outcome)
open CommonEffectRequestGeneration (Computation)
open CommonEffectClauseNormalisation (normalise)
open Core.PresenceGeneration (extend)
open CommonEffectFormula (Formula)
open CertifiedRigid (checked)

variable {s : Nat}

def resume (i : Input s) : Outcome s :=
  match infer i with
  | .deferred raw =>
    let f := MultiRigidTrial.prepare raw
    match normalise f with
    | none => .deferred f
    | some clauses =>
      if (clauses.map DenseClauses.compact).all checked then MultiRigidTrial.resume i else .deferred f
  | actual => actual

theorem resume_sound (i : Input s) (ok : i.Admissible) (a : Alternative s)
    (member : a ∈ (resume i).alternatives)
    (rows : a.RParameters) (values : a.VParameters) :
    Declarative i (a.instantiate rows values) := by
  unfold resume at member
  cases got : infer i with
  | malformedDeclarations => simp [got,Outcome.alternatives] at member
  | rejected => simp [got,Outcome.alternatives] at member
  | inferred _ =>
    exact Yulang.I142.C677.resolved_recursive_core_sound142 _ i ok a
      (by simpa only [got] using member) rows values
  | deferred before =>
    simp only [got] at member
    split at member
    · simp [Outcome.alternatives] at member
    · split at member
      · exact MultiRigidTrial.resume_sound i ok a member rows values
      · simp [Outcome.alternatives] at member

theorem pending_exact (i : Input s) (f : Formula s (Option Empty)) (got : resume i = .deferred f)
    (out : Computation) : f.Holds (extend Empty.elim out) ↔ Declarative i out := by
  unfold resume at got
  cases first : infer i with
  | malformedDeclarations => simp [first] at got
  | rejected => simp [first] at got
  | inferred _ => simp [first] at got
  | deferred before =>
    have original :=
      (MultiRigidTrial.prepare_exact before out).trans
        (Yulang.I143.C678.actualDeferred_exact i before first out)
    simp only [first] at got
    split at got
    · cases got
      exact original
    · split at got
      · exact MultiRigidTrial.pending_exact i f got out
      · cases got
        exact original

theorem rejected_after_deferred (i : Input s) (raw : Formula s (Option Empty))
    (first : infer i = .deferred raw) (final : resume i = .rejected) :
    ¬ ∃ out, Declarative i out := by
  rintro ⟨out,typed⟩
  unfold resume at final
  simp only [first] at final
  split at final
  · contradiction
  · rename_i cs normal
    split at final
    · rename_i cert
      obtain ⟨a,member,_,_,_⟩ :=
        CertifiedRigid.resumed_readback i raw first cs normal cert out typed
      simp [final,Outcome.alternatives] at member
    · contradiction

end Yulang.I143.C679.GuardedFinish
