import Yulang.I144LegacyReuseC691

/-! Kernel receipt for the unchanged echo replay. The callback returns
its actual normalized clause; the annotation below is only a readback
check and is never supplied to inference. -/
namespace Yulang.I144.C691.EchoReceipt
open Yulang.I142.C677 (infer raw Declarative)
open Yulang.I141.C675 (eraseZeroUniversals)
open CommonEffectClauseNormalisation (normalise)
open CommonEffectPreparedGeneration (prepare)
open C691.InheritedGround (actual_exact_from_receipt principal_from_minimum)
open CommonEffectRequestGeneration (Computation)
open Yulang.I143.C687
open Yulang.I143.C678 (reduceDeferred)

def echoClause : Yulang.CommonEffectClauses.Clause 1 (Option Empty) := ⟨8,[
  (.tyLe (.base Yulang.Inference.Base.bool) (.var (.inl 7))),
  (.rowLe .empty (.var (.inl 0))),
  (.rowLe (.union (.var (.inl 0)) (.union (.head 31) .empty)) (.var (.inl 7))),
  (.tyLe (.var (.inl 7)) (.var (.inl 6))),
  (.rowLe .empty (.var (.inl 6))),
  (.tyLe (.var (.inl 6)) (.var (.inr none))),
  (.tyLe (.var (.inl 7)) (.var (.inr none))),
  (.rowLe (.var (.inl 4)) .empty),
  (.rowLe (.var (.inl 7)) (.var (.inl 3))),
  (.rowLe .empty (.var (.inl 2))),
  (.rowLe .empty (.var (.inl 4))),
  (.rowLe (.union (.var (.inl 2)) (.var (.inl 3))) (.var (.inl 5))),
  (.rowLe (.union (.residual [31] (.var (.inl 7))) (.union (.var (.inl 6)) (.var (.inl 5)))) (.var (.inr none)))]⟩

abbrev original := C690.Controls.echo
def rawClean := eraseZeroUniversals (raw original)
def prior := prepare rawClean

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
set_option cbv.maxSteps 160000

theorem direct_not_yet : normalise rawClean = none := rfl
theorem prepared_not_yet : normalise prior = none := by cbv

theorem actual_pending : infer original = .deferred prior := by
  have good : original.Admissible := EchoApply.close_admissible
  have d : normalise (eraseZeroUniversals (raw original)) = none := direct_not_yet
  have p : normalise (prepare (eraseZeroUniversals (raw original))) = none := prepared_not_yet
  simp only [infer,good.2,good.1,ite_true,d,p]
  rfl
  
theorem actual_clause : normalise (reduceDeferred prior) = some [echoClause] := by cbv

theorem clause_passes : Yulang.I143.C678.DirectRecovery.clauseCheck echoClause = true := rfl

theorem echo_receipt : DeferredReceipt.checked original = true := by
  simp only [DeferredReceipt.checked,DeferredReceipt.clauses?,actual_pending,actual_clause,
    List.all_cons,List.all_nil,clause_passes,Bool.and_self]

theorem actual_echo_exact (out : Computation) :
    Declarative original out ↔ ∃ p ∈ (run (C690.Controls.ground original)).results, p.Up () out :=
  actual_exact_from_receipt _ EchoApply.close_admissible (by decide) echo_receipt
    ⟨_,EchoApply.minimum_typed⟩ out

theorem actual_echo_principal :
    ∃ p ∈ (run (C690.Controls.ground original)).results, ∀ out, Declarative original out ↔ p.Up () out :=
  principal_from_minimum (C690.Controls.ground original) () EchoApply.minimum EchoApply.declarative_exact
    ((actual_echo_exact EchoApply.minimum).mp EchoApply.minimum_typed)

end Yulang.I144.C691.EchoReceipt
