import Yulang.GeneralDeclarativeI65I74G08PlainMergeSyntax517
import Yulang.GeneralDeclarativeI65I74G07AuthoredJoinedFrame510

set_option maxHeartbeats 24000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517
open GeneralDeclarationPatterns (Pattern normalize merge mergePayload variantRow rowPattern)
open GeneralDeclarativeWitnessDeclaredState357 (Joined)
open CommonNominalFullCarrier (Equivalent)

inductive PlainPayloadFormula517 : Pattern → Prop where
  | binder (n : Nat) : PlainPayloadFormula517 (.var n)
  | join {a b : Pattern} : PlainPayloadFormula517 a → PlainPayloadFormula517 b →
      PlainPayloadFormula517 (.join a b)

def wholePlainPayloadPattern517 : PlainTagTree517 → Pattern
  | .binder n => .var n
  | .merge l r => mergePayload (wholePlainPayloadPattern517 l) (wholePlainPayloadPattern517 r)

theorem same_tag_merge_normalizes_to_one_tag_without_synthesizing_nominal_heads517
    (tag : Nat) (a b : Pattern) :
    merge (.variant tag a) (.variant tag b) = .variant tag (mergePayload a b) := by
  by_cases same : a = b
  · subst b; simp [merge,mergePayload]
  · simp [merge,mergePayload,variantRow,rowPattern,Variants.Merged.normalize,Variants.Merged.Raw.insert,same]

theorem every_plain_group_normalizes_to_the_same_tag_with_its_whole_plain_formula517
    (tag : Nat) (tree : PlainTagTree517) :
    normalize (authoredPlainTagTree517 tag tree) =
      .variant tag (wholePlainPayloadPattern517 tree) := by
  induction tree with
  | binder n => rfl
  | merge l r hl hr =>
    simp only [authoredPlainTagTree517,normalize,hl,hr,wholePlainPayloadPattern517,
      same_tag_merge_normalizes_to_one_tag_without_synthesizing_nominal_heads517]

theorem whole_plain_formula_has_no_nominal_constructor517 (tree : PlainTagTree517) :
    PlainPayloadFormula517 (wholePlainPayloadPattern517 tree) := by
  induction tree with
  | binder n => exact .binder n
  | merge l r ihl ihr =>
    simp only [wholePlainPayloadPattern517,mergePayload]
    split
    · exact ihl
    · exact .join ihl ihr

theorem a_certified_covariant_nominal_merge_is_not_read_as_a_plain_group517
    {s d impl} (joined : Joined s d impl) (tag : Nat) :
    (readPlainTagTree517 tag joined.written).isSome = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨tree,seen⟩ := Option.isSome_iff_exists.mp yes
  have event := any_read_plain_group_is_the_exact_written_plain_same_tag_pattern517 tag seen
  have normal := joined.normalized
  rw [event,every_plain_group_normalizes_to_the_same_tag_with_its_whole_plain_formula517] at normal
  have eq := (Pattern.variant.inj normal).2
  have plain := whole_plain_formula_has_no_nominal_constructor517 tree
  rw [eq] at plain
  cases plain with
  | join first _ => cases first

theorem previously_approved_covariant_nominal_uses_the_whole_join_in_every_original_fit517
    {s demand d} (a : Joined s demand d)
    (m : GeneralNominalCommonBridge.Assignment)
    (v : GeneralDeclarativeWitnessDeclaredState357.Views)
    (fit : GeneralDeclarativeWitnessDeclaredState357.ModelsCurrent s m v) :
    (∀ tag, (readPlainTagTree517 tag a.written).isSome = false) ∧
    (∀ row ∈ GeneralDeclarativeWitnessDeclaredState357.pointSpans a.firstBinder a.lastBinder a.actualValue,
      Equivalent (m row.2.center).1 (.union (m a.firstValue).1 (m a.lastValue).1)) :=
  ⟨a_certified_covariant_nominal_merge_is_not_read_as_a_plain_group517 a,
    (GeneralDeclarativeWitnessDeclaredState357.joined_values a m v fit).2⟩

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
