import Yulang.I143StripCondition687

/-! Exact scoped receipts for the existing raw and prepared
normalization paths, paired with the deferred C678 receipt. -/
namespace Yulang.I143.C687.DirectReceipt
open Yulang.I142.C677 (Input Declarative raw infer)
open Yulang.I141.C675 (Outcome eraseZeroUniversals solveClause)
open CommonEffectClauses (Clause)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (extend)
open C678.DirectRecovery (clauseCheck clauseCheck_grammar)

def initial (i : Input s) := eraseZeroUniversals (raw i)
def second (i : Input s) := CommonEffectPreparedGeneration.prepare (initial i)

def clauses? (i : Input s) : Option (List (Clause s (Option Empty))) :=
  (CommonEffectClauseNormalisation.normalise (initial i)).orElse
    (fun _ => CommonEffectClauseNormalisation.normalise (second i))

def checked (i : Input s) : Bool := match clauses? i with
  | some cs => cs.all clauseCheck
  | none => false

theorem second_members (i : Input s) (ad : i.Admissible)
    (before : CommonEffectClauseNormalisation.normalise (initial i) = none)
    (ready : CommonEffectClauseNormalisation.normalise (second i) = some cs) :
    (infer i).alternatives = cs.flatMap solveClause := by
  unfold infer
  have h1 := ad.1
  have h2 := ad.2
  simp only [h2,h1,↓reduceIte]
  change (match CommonEffectClauseNormalisation.normalise (initial i) with
    | some clauses =>
      match clauses.flatMap solveClause with
      | [] => .rejected
      | first :: rest => .inferred (first :: rest)
    | none => match CommonEffectClauseNormalisation.normalise (second i) with
      | some clauses =>
        match clauses.flatMap solveClause with
        | [] => .rejected
        | first :: rest => .inferred (first :: rest)
      | none => .deferred (second i) : Outcome s).alternatives = _
  rw [before,ready]
  cases row : cs.flatMap solveClause <;> simp [row,Outcome.alternatives]

theorem second_represents (i : Input s) (ad : i.Admissible)
    (before : CommonEffectClauseNormalisation.normalise (initial i) = none)
    (ready : CommonEffectClauseNormalisation.normalise (second i) = some cs)
    (checked : cs.all clauseCheck = true)
    (out : Computation) (typed : Declarative i out) :
    ∃ a ∈ (infer i).alternatives, ∃ (rr : a.RParameters) (vv : a.VParameters),
      Common.CompEquivalent (a.instantiate rr vv) out := by
  let e := extend Empty.elim out
  have root := (Yulang.I142.C677.raw_models_exact142 i out).mpr typed
  have similar := (Yulang.I141.C676.erase_zero_universals_exact (raw i) e).mpr root
  have exactForm := (CommonEffectPreparedGeneration.prepare_exact (initial i) e).mpr similar
  obtain ⟨clause,mem,model⟩ := (CommonEffectClauseNormalisation.normalise_exact _ _ ready e).mpr exactForm
  have grammar := clauseCheck_grammar clause (List.all_eq_true.mp checked clause mem)
  obtain ⟨a,ret,rr,vv,eq⟩ := C678.ClauseRecovery.solveClause_recovers_normal clause out model grammar.1 grammar.2
  rw [second_members i ad before ready]
  exact ⟨a,List.mem_flatMap.mpr ⟨clause,mem,ret⟩,rr,vv,eq⟩

theorem readback (i : Input s) (ad : i.Admissible) (cert : checked i = true) (out : Computation)
    (typed : Declarative i out) :
    ∃ a ∈ (infer i).alternatives, ∃ (rr : a.RParameters) (vv : a.VParameters),
      Common.CompEquivalent (a.instantiate rr vv) out := by
  unfold checked clauses? at cert
  cases prior : CommonEffectClauseNormalisation.normalise (initial i) with
  | none =>
    rw [prior] at cert
    cases lookup : CommonEffectClauseNormalisation.normalise (second i) with
    | none => simp [lookup] at cert
    | some cs =>
      exact second_represents i ad prior lookup (by simpa [lookup] using cert) out typed
  | some cs =>
    exact C678.DirectRecovery.infer_direct_recovers i ad.1 ad.2 cs prior
      (by simpa [prior] using cert) out typed

end Yulang.I143.C687.DirectReceipt
