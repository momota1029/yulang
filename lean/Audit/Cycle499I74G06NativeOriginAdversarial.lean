import Yulang.GeneralDeclarativeI65I74G06NativeSourcePair499
import Yulang.GeneralDeclarativeI65I74TwoRoleOpenWhereFixture498

set_option maxHeartbeats 10000000
namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open GeneralDeclarativeI65 (Origin Alias OriginRoute)
open CommonRecursiveNominalIntervals (Endpoint)
open GeneralDeclarationPatterns (Pattern)
open GeneralDeclarativeWhere319 (Capture)

/-- Two original endpoint rows, plus a competing stored row with the same
physical slot and syntax and a different full issuer path. They can coexist
as source rows; the owned authored alias, not physical equality, decides. -/
private def originLow : Origin := ⟨900,[80,3,2],.nominal 99 [.inl (.point (.ordinary (.var 21)))]⟩
private def originHigh : Origin := ⟨901,[80,3,2],.nominal 99 [.inl (.point (.ordinary (.var 22)))]⟩
private def spoof : Origin := {originHigh with issuer := [80,3,9]}
private def short : Origin := {originHigh with issuer := [80,3]}

private def genuineAlias : Alias := ⟨911,901,[80,3,2]⟩
private def lowAlias : Alias := ⟨910,900,[80,3,2]⟩
private def s : GeneralDeclarativeI65.State :=
  { sourceProblem498.old.state.core with
    origins := [originLow,originHigh,spoof,short],
    routes := [lowAlias,genuineAlias] }

private def requestNames : Capture := ⟨910,915,911⟩
private def pat : Pattern := .app 99 [.var 8]
private def readOrigins (argument : Capture) (i j : Nat) :=
  (readG06NativeSourcePair499 s argument pat i j).map
    (fun (l,h) => (l.slot,l.issuer,h.slot,h.issuer))

/-- Numerically correct slots and identical endpoint syntax are not enough.
The original indexed authored alias checks the whole issuer, including the
last ordinal, and the partial path is not a prefix permission. -/
theorem indexed_native_alias_requires_the_full_original_issuer499 :
    readOrigins requestNames 0 1 = some (900,[80,3,2],901,[80,3,2]) ∧
    readOrigins requestNames 0 2 = none ∧
    readOrigins requestNames 0 3 = none ∧
    readOrigins requestNames 0 4 = none ∧
    readOrigins requestNames 1 0 = none := by
  decide +kernel

/-- Old direct routes have no requesting-occurrence premise: an indexed
authored origin at the exact slot is direct even with a different issuer.
This is the existing judgment, not an attestation about the active parent. -/
theorem direct_native_origin_preserves_issuer_but_has_no_parent_ownership_test499 :
    readOrigins ⟨900,915,901⟩ 0 2 = some (900,[80,3,2],901,[80,3,9]) := by
  decide +kernel

#print axioms indexed_native_alias_requires_the_full_original_issuer499
#print axioms direct_native_origin_preserves_issuer_but_has_no_parent_ownership_test499
end Yulang.GeneralDeclarativeI65.I72.G06Scope498
