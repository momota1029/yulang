import Yulang.I143Subsumption687

/-! Exact input-to-output characterization on scopes checked from the
actual C677 normalization or C678 deferred clause path. This does not
assume that all source inputs pass either check. -/
namespace Yulang.I143.C687.CheckedImage
open Yulang.I142.C677 (Input Declarative infer)
open Yulang.I141.C675 (Outcome solveClause)
open CommonEffectRequestGeneration (Computation)
open C678 (resume)
open DirectReceipt (initial second)

theorem resume_of_direct (i : Input s) (ad : i.Admissible)
    (cert : DirectReceipt.checked i = true) : resume i = infer i := by
  unfold resume infer
  have a := ad.1
  have b := ad.2
  simp only [a,b,↓reduceIte]
  change (match (match CommonEffectClauseNormalisation.normalise (initial i) with
    | some clauses => match clauses.flatMap solveClause with
      | [] => .rejected
      | first :: rest => .inferred (first :: rest)
    | none => match CommonEffectClauseNormalisation.normalise (second i) with
      | some clauses => match clauses.flatMap solveClause with
        | [] => .rejected
        | first :: rest => .inferred (first :: rest)
      | none => .deferred (second i) : Outcome s) with
    | .deferred _ => _
    | other => other) = _
  unfold DirectReceipt.checked DirectReceipt.clauses? at cert
  cases norm : CommonEffectClauseNormalisation.normalise (initial i) with
  | some cs =>
    rw [show CommonEffectClauseNormalisation.normalise (Yulang.I141.C675.eraseZeroUniversals (Yulang.I142.C677.raw i)) = _ from norm]
    cases h : cs.flatMap solveClause <;> simp only [h]
  | none =>
    rw [show CommonEffectClauseNormalisation.normalise (Yulang.I141.C675.eraseZeroUniversals (Yulang.I142.C677.raw i)) = _ from norm]
    cases secondNorm : CommonEffectClauseNormalisation.normalise (second i) with
    | some cs =>
      rw [show CommonEffectClauseNormalisation.normalise (CommonEffectPreparedGeneration.prepare (Yulang.I141.C675.eraseZeroUniversals (Yulang.I142.C677.raw i))) = _ from secondNorm]
      cases h : cs.flatMap solveClause <;> simp only [h]
    | none => simp [norm, secondNorm] at cert

def covered (i : Input s) : Bool :=
  DirectReceipt.checked i || DeferredReceipt.checked i

theorem exact (i : Input s) (ad : i.Admissible) (cert : covered i = true) (out : Computation) :
    Declarative i out ↔
      ∃ a ∈ (resume i).alternatives, ∃ (rr : a.RParameters) (vv : a.VParameters),
        Common.CompEquivalent (a.instantiate rr vv) out := by
  constructor
  · intro typed
    rcases Bool.or_eq_true_iff.mp cert with direct | deferred
    · rw [resume_of_direct i ad direct]
      exact DirectReceipt.readback i ad direct out typed
    · exact DeferredReceipt.checked_readback i deferred out typed
  · rintro ⟨a,mem,rr,vv,eq⟩
    exact (Subsumption.equivalent i _ out eq).mp (C678.resume_sound i ad a mem rr vv)

theorem checked_no_alternative (i : Input s) (ad : i.Admissible) (cert : covered i = true)
    (empty : (resume i).alternatives = []) : ∀ out, ¬ Declarative i out := by
  intro out typed
  obtain ⟨a,m,_,_,_⟩ := (exact i ad cert out).mp typed
  simp [empty] at m

end Yulang.I143.C687.CheckedImage
