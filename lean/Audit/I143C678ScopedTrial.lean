import Yulang.I143ScopedResumeTrial678
import Yulang.I143MixedPairShape678

namespace Yulang.I143.C678.ScopedTrial.Audit

open Yulang.I142.C677 (Input infer)
open CommonEffectRequestGeneration (Declaration)
open CommonEffectFormula (Formula)
open Core.PresenceGeneration (TyTerm RowTerm Comp)

set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

private def echo : Declaration Empty :=
  ⟨1,31,[],.var (.inr 0),.var (.inr 0)⟩
private def echoInput : Input 1 := ⟨[echo], [], .handler .all 0
  (.request 0 (.lit .bool)) (.var 0) (.app (.var 1) (.var 0))⟩
private def wrong : Input 1 := ⟨[echo], [], .handler .all 0
  (.request 0 (.lit .bool)) (.var 0) (.app (.lit .int) (.var 0))⟩

#guard (infer MixedShape.input).residual.isSome
#guard (Yulang.I143.C678.resume MixedShape.input).residual.isSome
#guard (resume MixedShape.input).residual.isNone
#guard (resume MixedShape.input).alternatives.length == 1
#guard (resume echoInput).alternatives.length == 1
#guard match resume wrong with
  | .rejected => true
  | _ => false

private abbrev Root := Unit ⊕ Fin 1
private def capturedResult : TyTerm (Option Root) := .var (some (.inl ()))
private def rigid : TyTerm (Option Root) := .var (some (.inr 0))
private def term (incoming : RowTerm (Option Root)) (result : TyTerm (Option Root)) :
    Formula 1 Root :=
  .existsSlot (.and (.core (.tyLe (.pair rigid (.arrow rigid incoming result .empty))
    capturedResult)) (.rowLe (.var none) .empty))

private def good : Formula 1 Root := term .empty capturedResult
private def heldValue : Formula 1 Root := term .empty (.var none)
private def heldRow : Formula 1 Root := term (.var none) capturedResult
private def liveOr : Formula 1 Root := .or good (.core .top)

#guard (MixedFactor.factor some good).tests.length == 1
#guard (MixedFactor.factor some heldValue).tests.isEmpty
#guard (MixedFactor.factor some heldRow).tests.isEmpty
#guard (MixedFactor.factor some liveOr).tests.isEmpty
#guard (MixedFactor.factor some (.or good (.core .bot))).tests.length == 1

private abbrev Local := Unit ⊕ Fin 2
private def positive : Formula 1 Local :=
  .and (.core (.tyLe (.var (.inr 1)) (.var (.inr 0))))
    (.core (.tyLe (.pair (.var (.inr 0)) (.base .bool)) (.var (.inl ()))))
private def opposite : Formula 1 Local :=
  .and (.core (.tyLe (.var (.inr 1)) (.var (.inr 0))))
    (.core (.tyLe (.var (.inl ())) (.pair (.var (.inr 0)) (.base .bool))))
private def selfDependent : Formula 1 Local :=
  .and (.core (.tyLe (.pair (.var (.inr 0)) (.base .bool)) (.var (.inr 0))))
    (.core (.tyLe (.var (.inr 0)) (.var (.inl ()))))

#guard (ScopedLower.trySplice positive).isSome
#guard (ScopedLower.trySplice opposite).isNone
#guard (ScopedLower.trySplice selfDependent).isNone

/-- Any actual mixed trial readback is above the exact canonical source
computation. This is a lower bound on the output, not recovery in the
opposite direction. The control above checks that the list is nonempty. -/
theorem mixed_readback_above_least (a : Yulang.I141.C675.Alternative 1)
    (mem : a ∈ (resume MixedShape.input).alternatives) (rows : a.RParameters)
    (values : a.VParameters) :
    Comp.le Common.model MixedShape.least (a.instantiate rows values) := by
  have admissible : MixedShape.input.Admissible := by
    unfold Input.Admissible MixedShape.input
    decide +kernel
  exact (MixedShape.declarative_iff_least _).mp (resume_sound _ admissible a mem rows values)

end Yulang.I143.C678.ScopedTrial.Audit

#print axioms Yulang.I143.C678.ScopedLower.valueFree_replace
#print axioms Yulang.I143.C678.ScopedLower.plug_eval
#print axioms Yulang.I143.C678.ScopedLower.splice_exact
#print axioms Yulang.I143.C678.ScopedLower.trySplice_exact
#print axioms Yulang.I143.C678.ScopedLower.pick_exact
#print axioms Yulang.I143.C678.ScopedLower.pass_exact
#print axioms Yulang.I143.C678.MixedFactor.extract_exact
#print axioms Yulang.I143.C678.MixedFactor.factor_exact
#print axioms Yulang.I143.C678.MixedFactor.compactOne_exact
#print axioms Yulang.I143.C678.MixedFactor.pass_exact
#print axioms Yulang.I143.C678.ScopedTrial.prepare_exact
#print axioms Yulang.I143.C678.ScopedTrial.resume_sound
#print axioms Yulang.I143.C678.ScopedTrial.pending_exact
#print axioms Yulang.I143.C678.ScopedTrial.Audit.mixed_readback_above_least
