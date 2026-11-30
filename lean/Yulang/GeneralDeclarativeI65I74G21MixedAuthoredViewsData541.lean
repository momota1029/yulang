import Yulang.GeneralDeclarativeI65I74G21NormalizedAuthoredRows541

set_option maxHeartbeats 2000000
namespace Yulang.G21OriginalKind535.Actual.Cyclic537
open Core.PresenceGeneration (TyTerm)
open GeneralDeclarativeWitnessDeclaredState357 (AuthoredNominal)

def actualMixedView541 (t : TyTerm Nat) (effectName : Nat) : AuthoredNominal :=
  ⟨51,31,9,[.value t,.row (.var effectName),.value (.base .int)]⟩

def actualNestedLiteral541 : TyTerm Nat :=
  .arrow (.required 19 (.pair (.base .int) (.var 8))) (.join (.var 7) .empty)
    (.base .int) (.join .empty (.var 13))

def writtenMixedViews541 (a b : TyTerm Nat) : List AuthoredNominal :=
  [actualMixedView541 a 5,actualMixedView541 b 13]

def expectedMixedViewConstraints541 : AuthoredRowPairs540 :=
  [(.named 5,.named 5),(.named 5,.named 13),(.named 13,.named 5),(.named 13,.named 13)]

theorem literal_mixed_authored_view_lists_keep_every_nested_value_shape541 :
    compileAuthoredVisible540 (writtenMixedViews541 actualNestedLiteral541 actualNestedLiteral541) = none ∧
    compileMixedLiteralAuthoredVisible541 (writtenMixedViews541 actualNestedLiteral541 actualNestedLiteral541) =
      some expectedMixedViewConstraints541 := by
  decide +kernel

theorem actual_alias_pair_needs_proved_desugaring_but_keeps_the_same_row_constraints541 :
    compileMixedLiteralAuthoredVisible541
      (writtenMixedViews541 (.required 19 (.base .int)) (.record 19 (.base .int) .emptyRecord)) = none ∧
    compileDesugaredAuthoredVisible541
      (writtenMixedViews541 (.required 19 (.base .int)) (.record 19 (.base .int) .emptyRecord)) =
        some expectedMixedViewConstraints541 := by
  decide +kernel

theorem differing_literal_union_views_remain_unsupported_in_the_exact_readers541 :
    compileMixedLiteralAuthoredVisible541
      (writtenMixedViews541 (.base .int) (.union (.base .int) (.base .int))) = none ∧
    compileNormalizedAuthoredViews541
      (writtenMixedViews541 (.base .int) (.union (.base .int) (.base .int))) = none := by
  decide +kernel

end Yulang.G21OriginalKind535.Actual.Cyclic537
