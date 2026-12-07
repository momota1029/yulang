import Yulang.I143RepeatedSpineDecoder687
import Yulang.I143DirectRecovery678

/-! Checked exact receipt of the existing C678 deferred clause path.
It starts from the actual frozen input and delegates to the unchanged
solver, never feeding a caller-provided output into inference. -/
namespace Yulang.I143.C687.DeferredReceipt
open Yulang.I142.C677 (Input Declarative infer)
open Yulang.I141.C675 (Outcome Alternative solveClause)
open CommonEffectFormula (Formula)
open CommonEffectClauses (Clause)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (extend)
open C678 (resume reduceDeferred actualDeferred_exact reduceDeferred_exact)
open C678.DirectRecovery (clauseCheck clauseCheck_grammar)

def clauses? (i : Input s) : Option (List (Clause s (Option Empty))) :=
  match infer i with
  | .deferred f => CommonEffectClauseNormalisation.normalise (reduceDeferred f)
  | _ => none

def checked (i : Input s) : Bool :=
  match clauses? i with
  | some terms => terms.all clauseCheck
  | none => false

theorem actual_members (i : Input s) (pending : infer i = .deferred f)
    (prepared : CommonEffectClauseNormalisation.normalise (reduceDeferred f) = some clauses) :
    (resume i).alternatives = clauses.flatMap solveClause := by
  unfold resume
  rw [pending]
  change (match CommonEffectClauseNormalisation.normalise (reduceDeferred f) with
    | none => .deferred (reduceDeferred f)
    | some cs => match cs.flatMap solveClause with
      | [] => .rejected
      | a :: rest => .inferred (a :: rest) : Outcome s).alternatives = _
  rw [prepared]
  cases h : clauses.flatMap solveClause <;> simp [h,Outcome.alternatives]

theorem checked_readback (i : Input s) (cert : checked i = true)
    (out : Computation) (typed : Declarative i out) :
    ∃ a ∈ (resume i).alternatives,
      ∃ (rows : a.RParameters) (values : a.VParameters), Common.CompEquivalent (a.instantiate rows values) out := by
  unfold checked clauses? at cert
  cases entrance : infer i with
  | rejected | malformedDeclarations | inferred _ => simp [entrance] at cert
  | deferred f =>
    rw [entrance] at cert
    cases proof : CommonEffectClauseNormalisation.normalise (reduceDeferred f) with
    | none => simp [proof] at cert
    | some clauses =>
      have checkAll : clauses.all clauseCheck = true := by simpa only [proof] using cert
      have semantics := (reduceDeferred_exact f out).mpr ((actualDeferred_exact i f entrance out).mpr typed)
      obtain ⟨c,mem,h⟩ := (CommonEffectClauseNormalisation.normalise_exact _ _ proof _).mpr semantics
      have grammar := clauseCheck_grammar c (List.all_eq_true.mp checkAll c mem)
      obtain ⟨a,ret,rows,values,eq⟩ := C678.ClauseRecovery.solveClause_recovers_normal c out h grammar.1 grammar.2
      rw [actual_members i entrance proof]
      exact ⟨a,List.mem_flatMap.mpr ⟨c,mem,ret⟩,rows,values,eq⟩

end Yulang.I143.C687.DeferredReceipt
