import Yulang.I143MultiRigidFactor679
import Yulang.I143JoinSplice679
import Yulang.I143DenseClauses679
import Yulang.I143ResolvedCoreResume678
import Yulang.I143NoRigidRecovery678

/-! A separate, sound exploratory pipeline following the frozen first
C678 obstruction. The frozen resume and completeness proposition are not
changed; this module does not assert global completeness or principality. -/
namespace Yulang.I143.C679.MultiRigidTrial

open Yulang.I142.C677 (Input Declarative infer)
open Yulang.I143.C678 (SameResidual reduceDeferred reduceDeferred_exact actualDeferred_exact)
open Yulang.I141.C675 (Outcome Alternative solveClause)
open CommonEffectRequestGeneration (Computation)
open CommonEffectFormula (Formula)
open CommonEffectClauses (Clause)
open Core.PresenceGeneration (extend)

variable {scopes : Nat}

def prepare (f : Formula scopes (Option Empty)) : Formula scopes (Option Empty) :=
  JoinSplice.clean (MultiRigidFactor.pass (JoinSplice.pass (reduceDeferred f)))

theorem prepare_exact (f : Formula scopes (Option Empty)) :
    SameResidual (prepare f) f := by
  intro out
  let e := extend Empty.elim out
  exact (JoinSplice.clean_exact _ e).trans ((MultiRigidFactor.pass_exact _ e).trans
    ((JoinSplice.pass_exact _ e).trans (reduceDeferred_exact f out)))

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
    | some clauses => finish (clauses.map DenseClauses.compact)
  | actual => actual

private theorem finish_members (clauses : List (Clause scopes (Option Empty))) :
    (finish clauses).alternatives = clauses.flatMap solveClause := by
  unfold finish
  split <;> simp_all [Outcome.alternatives]

theorem normal_members (input : Input scopes) (raw : Formula scopes (Option Empty))
    (pending : infer input = .deferred raw) (clauses : List (Clause scopes (Option Empty)))
    (normal : CommonEffectClauseNormalisation.normalise (prepare raw) = some clauses) :
    (resume input).alternatives = (clauses.map DenseClauses.compact).flatMap solveClause := by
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
      obtain ⟨c, member, returned⟩ := List.mem_flatMap.mp member
      obtain ⟨clause,found,rfl⟩ := List.mem_map.mp member
      have checked :=
        (CommonEffectClauseNormalisation.normalise_exact _ _ normal _).mp
          ⟨clause, found, (DenseClauses.compact_exact _ _).mp
            (Yulang.I141.C676.solve_clause_members_model _ _ returned rows values).2⟩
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


/-- A checked normal form can certify exact readback for an actual input.
Not a hypothesis in the fixed completeness contract. -/
def exactCheck (input : Input scopes) : Bool :=
  match infer input with
  | .deferred raw =>
    match CommonEffectClauseNormalisation.normalise (prepare raw) with
    | none => false
    | some cs => (cs.map DenseClauses.compact).all Yulang.I143.C678.NoRigid.clauseCheck
  | _ => false

theorem checked_readback (input : Input scopes) (valid : exactCheck input = true)
    (out : Computation) (typed : Declarative input out) :
    ∃ a ∈ (resume input).alternatives, ∃ (rows : a.RParameters) (values : a.VParameters),
      Common.CompEquivalent (a.instantiate rows values) out := by
  unfold exactCheck at valid
  split at valid
  next raw pending =>
    split at valid
    · contradiction
    · rename_i cs normal
      have source := (actualDeferred_exact input raw pending out).mpr typed
      have model := (prepare_exact raw out).mpr source
      obtain ⟨c,found,held⟩ := (CommonEffectClauseNormalisation.normalise_exact _ _ normal _).mpr model
      have denseMem : DenseClauses.compact c ∈ cs.map DenseClauses.compact :=
        List.mem_map.mpr ⟨c,found,rfl⟩
      obtain ⟨a,h,rows,values,eq⟩ := Yulang.I143.C678.NoRigid.solveClause_recovers (DenseClauses.compact c)
        out ((DenseClauses.compact_exact _ _).mpr held) (List.all_eq_true.mp valid _ denseMem)
      rw [normal_members input raw pending cs normal]
      exact ⟨a,List.mem_flatMap.mpr ⟨DenseClauses.compact c,denseMem,h⟩,rows,values,eq⟩
  next => contradiction

end Yulang.I143.C679.MultiRigidTrial
