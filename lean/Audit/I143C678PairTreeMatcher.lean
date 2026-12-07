import Yulang.I143PairTreeMatcher678
import Yulang.I143ScopedResumeTrial678
import Yulang.I143MixedPairShape678

namespace Yulang.I143.C678.PairTreeMatcher.Audit

open CommonEffectFormula (Formula)
open Core.PresenceGeneration (TyTerm)
open Yulang.I142.C677 (Input infer)
open CommonEffectRequestGeneration (Declaration)

private def hasPayload : Tree α → Bool
  | .payload => true
  | .pair a b => hasPayload a || hasPayload b
  | _ => false

private def hasContinuation : Tree α → Bool
  | .continuation .. => true
  | .pair a b => hasContinuation a || hasContinuation b
  | _ => false

private def leaves : {β : Type} → MixedFactor.View β α → Formula scopes β → Nat
  | _, v, .core (.tyLe src dst) =>
    match check v src, MixedFactor.lowerTy v dst with
    | some tree, some _ => if hasPayload tree && hasContinuation tree then 1 else 0
    | _, _ => 0
  | _, v, .and left right => leaves v left + leaves v right
  | _, v, .or (.core .bot) a => leaves v a
  | _, v, .or a (.core .bot) => leaves v a
  | _, v, .existsSlot a => leaves (MixedFactor.slotView v) a
  | _, v, .existsTypes _ a => leaves (MixedFactor.localView v) a
  | _, _, _ => 0

private def mixedUniversals : Formula scopes β → Nat
  | .forallTypes 1 f => leaves some f
  | .and a b | .or a b => mixedUniversals a + mixedUniversals b
  | .existsSlot a | .existsTypes _ a => mixedUniversals a
  | _ => 0

private def echo : Declaration Empty := ⟨1,31,[],.var (.inr 0),.var (.inr 0)⟩
private def mirror : Input 1 := ⟨[echo], [], .handler .all 0
  (.request 0 (.lit .bool)) (.var 0) (.pair (.var 1) (.var 0))⟩

private def seen (i : Input 1) : Option Nat :=
  (infer i).residual.map (fun f => mixedUniversals (ScopedLower.pass (reduceDeferred f)))

#guard seen MixedShape.input == some 1
#guard seen mirror == some 1

private abbrev Names := Option (Unit ⊕ Fin 1)
private def payload : TyTerm Names := .var (some (.inr 0))
private def captured : TyTerm Names := .var (some (.inl ()))
private def v : MixedFactor.View Names Unit := MixedFactor.slotView some

#guard (check v (.pair (.pair captured payload) (.arrow payload .empty captured .empty))).isSome
#guard (check v (.pair (.pair captured payload) (.arrow payload (.var none) captured .empty))).isNone

/- The real post-splice residual of each orientation has exactly one
recognized mixed bound. The currently frozen trial still does not run
this matcher, so the mirror remains its counterexample. -/
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem real_pair_observed : seen MixedShape.input = some 1 := by
  cbv

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem real_mirror_observed : seen mirror = some 1 := by
  cbv

end Yulang.I143.C678.PairTreeMatcher.Audit

#print axioms Yulang.I143.C678.PairTreeMatcher.Tree.max_exact
#print axioms Yulang.I143.C678.PairTreeMatcher.check_exact
#print axioms Yulang.I143.C678.PairTreeMatcher.universal_exact
#print axioms Yulang.I143.C678.PairTreeMatcher.Audit.real_pair_observed
#print axioms Yulang.I143.C678.PairTreeMatcher.Audit.real_mirror_observed
