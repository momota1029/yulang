import Yulang.I143ResolvedCoreResume678
import Yulang.I143ScopedLower678
import Yulang.I143MixedFactor678

/-! A separate, sound exploratory pipeline following the frozen first
C678 obstruction. The frozen resume and completeness proposition are not
changed; this module does not assert global completeness or principality. -/
namespace Yulang.I143.C678.ScopedTrial

open Yulang.I142.C677 (Input Declarative infer)
open Yulang.I141.C675 (Outcome Alternative solveClause)
open CommonEffectRequestGeneration (Computation)
open CommonEffectFormula (Formula)
open CommonEffectClauses (Clause)
open Core.PresenceGeneration (extend)

variable {scopes : Nat}

def prepare (f : Formula scopes (Option Empty)) : Formula scopes (Option Empty) :=
  MixedFactor.pass (ScopedLower.pass (reduceDeferred f))

theorem prepare_exact (f : Formula scopes (Option Empty)) :
    SameResidual (prepare f) f := by
  intro out
  let e := extend Empty.elim out
  exact (MixedFactor.pass_exact _ e).trans
    ((ScopedLower.pass_exact _ e).trans (reduceDeferred_exact f out))

private def finish (clauses : List (Clause scopes (Option Empty))) : Outcome scopes :=
  match clauses.flatMap solveClause with
  | [] => .rejected
  | a :: rest => .inferred (a :: rest)

def resume (input : Input scopes) : Outcome scopes :=
  match infer input with
  | .deferred raw =>
    let f := prepare raw
    match CommonEffectClauseNormalisation.normalise f with
    | none => .deferred f
    | some clauses => finish clauses
  | actual => actual

private theorem finish_members (clauses : List (Clause scopes (Option Empty))) :
    (finish clauses).alternatives = clauses.flatMap solveClause := by
  unfold finish
  split <;> simp_all [Outcome.alternatives]

theorem normal_members (input : Input scopes) (raw : Formula scopes (Option Empty))
    (pending : infer input = .deferred raw) (clauses : List (Clause scopes (Option Empty)))
    (normal : CommonEffectClauseNormalisation.normalise (prepare raw) = some clauses) :
    (resume input).alternatives = clauses.flatMap solveClause := by
  unfold resume
  simp only [pending, normal, finish_members]

/-- All actual returned trial alternatives have a declarative typing at
every assignment. This proof uses the original actual pending payload and
the existing actual packed solver; there is no selected candidate input. -/
theorem resume_sound (input : Input scopes) (h : input.Admissible)
    (a : Alternative scopes) (member : a ∈ (resume input).alternatives)
    (rows : a.RParameters) (values : a.VParameters) :
    Declarative input (a.instantiate rows values) := by
  unfold resume at member
  cases hi : infer input with
  | malformedDeclarations => simp [hi,Outcome.alternatives] at member
  | rejected => simp [hi,Outcome.alternatives] at member
  | inferred _ =>
    exact Yulang.I142.C677.resolved_recursive_core_sound142 _ input h a
      (by simpa only [hi] using member) rows values
  | deferred raw =>
    simp only [hi] at member
    split at member
    · simp [Outcome.alternatives] at member
    · rename_i clauses normal
      rw [finish_members] at member
      obtain ⟨clause, found, returned⟩ := List.mem_flatMap.mp member
      have checked :=
        (CommonEffectClauseNormalisation.normalise_exact _ _ normal _).mp
          ⟨clause, found, (Yulang.I141.C676.solve_clause_members_model _ _ returned rows values).2⟩
      exact (actualDeferred_exact input raw hi _).mp ((prepare_exact raw _).mp checked)

theorem pending_exact (input : Input scopes) (f : Formula scopes (Option Empty))
    (pending : resume input = .deferred f) (out : Computation) :
    f.Holds (extend Empty.elim out) ↔ Declarative input out := by
  unfold resume at pending
  cases hi : infer input with
  | malformedDeclarations => simp [hi] at pending
  | rejected => simp [hi] at pending
  | inferred _ => simp [hi] at pending
  | deferred raw =>
    simp only [hi] at pending
    split at pending
    · cases pending
      exact (prepare_exact raw out).trans (actualDeferred_exact input raw hi out)
    · unfold finish at pending
      split at pending <;> contradiction

end Yulang.I143.C678.ScopedTrial
