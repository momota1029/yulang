import Yulang.I143DirectRecovery678
import Audit.I143C678

namespace Yulang.I143.C678.BothCoverage

open Yulang.I142.C677 (Input Declarative infer raw)
open Yulang.I141.C675 (Resolved eraseZeroUniversals)
open Core.PresenceGeneration (Comp)
open CommonEffectRequestGeneration (Computation Declaration)

private def flip : Declaration Empty := ⟨0,19,[],.base .unit,.base .bool⟩
private def other : Declaration Empty := ⟨0,23,[],.base .unit,.base .bool⟩

private def unitC : Computation := Comp.pure Common.model (.base .unit)
private def boolC (row : Common.Row) : Computation := (.base .bool,row)
private def callback (row : Common.Row) : Computation :=
  Comp.pure Common.model (Comp.arrow Common.model unitC (boolC row))
private def resultPair (captured localRow : Common.Row) : Computation :=
  (Common.model.pair (.base .bool) (.base .bool), Common.rowJoin captured localRow)
private def thunkType (captured localRow : Common.Row) : Computation :=
  Comp.pure Common.model (Comp.arrow Common.model unitC (resultPair captured localRow))
private def runExpr : Resolved 1 :=
  .lam (.pair (.app (.var 1) (.lit .unit)) (.app (.var 0) (.lit .unit)))
private def armThunk (operation : Nat) : Resolved 1 :=
  .lam (.app (.var 1) (.lam (.request operation (.lit .unit))))
private def bothExpr : Input 1 := ⟨[flip,other], [],
  .lam (.letE runExpr (.pair (armThunk 0) (armThunk 1)))⟩




private def check : Bool :=
  match CommonEffectClauseNormalisation.normalise (eraseZeroUniversals (raw bothExpr)) with
  | none => false
  | some cs => cs.length == 2 && cs.all DirectRecovery.clauseCheck

#guard check

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
set_option cbv.maxSteps 4000000 in
theorem actualChecked : check = true := by
  cbv

/-- Every declarative result of this both AST is represented by a real
alternative returned by the frozen original entry. -/
theorem actual_both_all (out : Computation) (typed : Declarative bothExpr out) :
    ∃ a ∈ (infer bothExpr).alternatives, ∃ (rows : a.RParameters) (values : a.VParameters),
      Common.CompEquivalent (a.instantiate rows values) out := by
  have wk : bothExpr.declarations.wellKinded = true := by decide +kernel
  have distinct : (bothExpr.declarations.map Declaration.key).Nodup := by decide +kernel
  have checked := actualChecked
  unfold check at checked
  split at checked
  · contradiction
  · rename_i clauses computed
    exact DirectRecovery.infer_direct_recovers bothExpr wk distinct clauses computed
      (Bool.and_eq_true_iff.mp checked).2 out typed

private def opRow (key : Nat) : Common.Row := (CommonSignedRows.commonAlgebra 1).head key

def capturedResult (captured : Common.Row) : Computation :=
  Comp.pure Common.model (Comp.arrow Common.model (callback captured)
    (Comp.pure Common.model
      (Common.model.pair (thunkType captured (opRow 19)).1 (thunkType captured (opRow 23)).1)))

/-- The shared captured row may be arbitrary. The two local row readbacks
are allowed to differ (flip versus other). This quantifies over one actual
alternative and legitimate parameters for each captured row. -/
theorem shared_capture_actual (captured : Common.Row) :
    ∃ a ∈ (infer bothExpr).alternatives, ∃ (rows : a.RParameters) (values : a.VParameters),
      Common.CompEquivalent (a.instantiate rows values) (capturedResult captured) :=
  actual_both_all _ (Yulang.I143.C678.Audit.both_shared_capture_independent_local captured)

end Yulang.I143.C678.BothCoverage

#print axioms Yulang.I143.C678.DirectRecovery.clauseCheck_grammar
#print axioms Yulang.I143.C678.DirectRecovery.infer_direct_members
#print axioms Yulang.I143.C678.DirectRecovery.infer_direct_recovers
#print axioms Yulang.I143.C678.BothCoverage.actualChecked
#print axioms Yulang.I143.C678.BothCoverage.actual_both_all
#print axioms Yulang.I143.C678.BothCoverage.shared_capture_actual
