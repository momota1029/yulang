import Yulang.GeneralDeclarativeI65I74G06ProjectedMeaning498
import Yulang.GeneralDeclarativeI65I74ProjectedReadinessChange496

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open RetainedFull445 (FullProblem)
open GeneralDeclarativeWitnessOrigins350 (Table Attached)
open GeneralDeclarativeOrigins321 (Supported restriction)
open GeneralDeclarativeLowerKnown321 (Tag Knows)
open OpenTail414 (ProjectedConstructorChange496 a_false_to_true_lower_read_has_a_new_constructor_or_alias496)

theorem g06_where_key_keeps_the_actual_argument_capture498
    {p : FullProblem} (a : G06OriginalSite498 p) :
    a.key.whereArgumentNames[a.key.whereArgument]? = some (captureKey498 a.argument) := by
  simp [G06OriginalSite498.key,List.getElem?_map,a.argumentAt]

theorem equal_g06_where_keys_keep_the_same_original_lower_name498
    {p : FullProblem} (a b : G06OriginalSite498 p) (same : a.key = b.key) :
    a.argument.lower = b.argument.lower := by
  have keyA := g06_where_key_keeps_the_actual_argument_capture498 a
  rw [same] at keyA
  have keyB := g06_where_key_keeps_the_actual_argument_capture498 b
  have name := Option.some.inj (keyA.symm.trans keyB)
  exact congrArg Prod.fst name

theorem the_same_g06_marker_cannot_cover_both_unknown_and_known_lower498
    {p : FullProblem} {complete : Nat → Prop}
    {source : Supported p.old.state.core.current.ordinary complete}
    {allow : G06FrameAuthority498 p} {known : G06ConflictKey498 → Prop}
    (key : G06SiteKey498) (first : G06LocalMeaning498 source allow known (.delayed key)) :
    ¬ G06LocalMeaning498 source allow known (.ready key) := by
  intro second
  obtain ⟨_,a,_,keyA,_,unknown⟩ := first
  obtain ⟨_,b,_,keyB,_,⟨tag,evidence⟩⟩ := second
  have same := equal_g06_where_keys_keep_the_same_original_lower_name498 a b (keyA.trans keyB.symm)
  rw [← same] at evidence
  exact unknown tag evidence

theorem g06_newly_readable_original_argument_has_an_actual_new_route498
    {p : FullProblem} {old now : Table} {before after : Nat → Prop}
    {sourceBefore : Supported p.old.state.core.current.ordinary before}
    {sourceAfter : Supported p.old.state.core.current.ordinary after}
    (previous : G06SupportExact498 sourceBefore old) (current : G06SupportExact498 sourceAfter now)
    (a : G06OriginalSite498 p)
    (unknown : ∀ tag, ¬ Knows (restriction sourceBefore) a.argument.lower tag)
    (known : ∃ tag, Knows (restriction sourceAfter) a.argument.lower tag) :
    ∃ att : Attached p.old.state.core.current.ordinary now,
      ∃ tag : Tag, ProjectedConstructorChange496 (old := old) att a.argument.lower tag := by
  obtain ⟨one⟩ := previous.1
  obtain ⟨two⟩ := current.1
  have no := (g06_negative_lower_test_is_exact_for_independent_support498 previous _).mpr unknown
  have yes := (g06_positive_lower_test_is_exact_for_independent_support498 current _).mpr known
  exact ⟨two,a_false_to_true_lower_read_has_a_new_constructor_or_alias496 one two _ no yes⟩

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
