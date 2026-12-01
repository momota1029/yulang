import Yulang.GeneralDeclarativeI65I74G21ActualRequiredDesugaring541
import Yulang.GeneralDeclarativeI65I74G21ExactAuthoredTransport541

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535
open GeneralDeclarativeI65 (State Model)
open GeneralNominalCommonBridge (Assignment)
open CommonNominalConstraints (ArgumentTerm)
open GeneralDeclarativeWitnessDeclaredState357 (AuthoredNominal Value evaluate)

def desugarAuthoredArgument541 : ArgumentTerm Nat → ArgumentTerm Nat
  | .value t => .value (desugarRequiredValue541 t)
  | .row t => .row t

theorem desugaring_authored_arguments_preserves_actual_values_and_rows541
    (m : Assignment) (a : ArgumentTerm Nat) :
    evaluate m (desugarAuthoredArgument541 a) = evaluate m a := by
  cases a with
  | row t => rfl
  | value t =>
    exact congrArg Sum.inl (required_desugaring_preserves_literal_evaluation_in_the_actual_full_carrier541 m t)

def desugarAuthoredView541 (v : AuthoredNominal) : AuthoredNominal :=
  {v with arguments := v.arguments.map desugarAuthoredArgument541}

theorem the_original_stored_view_is_unchanged_by_this_proved_desugaring541
    (m : Assignment) (v : AuthoredNominal) :
    authoredCanonicalValue540 m (desugarAuthoredView541 v) = authoredCanonicalValue540 m v := by
  change Value.mk v.tag v.name ((v.arguments.map desugarAuthoredArgument541).map (evaluate m)) =
    Value.mk v.tag v.name (v.arguments.map (evaluate m))
  apply congrArg (Value.mk v.tag v.name)
  rw [List.map_map]
  apply List.map_congr_left
  intro a _
  exact desugaring_authored_arguments_preserves_actual_values_and_rows541 m a

theorem desugaring_each_view_preserves_exact_independent_same_slot_agreement541
    (m : Assignment) (vs : List AuthoredNominal) :
    AuthoredViewAgreement540 m (vs.map desugarAuthoredView541) ↔
      AuthoredViewAgreement540 m vs := by
  constructor
  · intro good a ha b hb same
    have eq := good (desugarAuthoredView541 a) (List.mem_map.mpr ⟨a,ha,rfl⟩)
      (desugarAuthoredView541 b) (List.mem_map.mpr ⟨b,hb,rfl⟩) same
    simpa only [the_original_stored_view_is_unchanged_by_this_proved_desugaring541] using eq
  · intro good a ha b hb same
    obtain ⟨a',ha',rfl⟩ := List.mem_map.mp ha
    obtain ⟨b',hb',rfl⟩ := List.mem_map.mp hb
    rw [the_original_stored_view_is_unchanged_by_this_proved_desugaring541,
      the_original_stored_view_is_unchanged_by_this_proved_desugaring541]
    exact good a' ha' b' hb' same

def compileDesugaredAuthoredVisible541 (vs : List AuthoredNominal) : Option AuthoredRowPairs540 :=
  compileMixedLiteralAuthoredVisible541 (vs.map desugarAuthoredView541)

theorem compiler_after_proved_required_desugaring_is_exact_against_the_unmodified_source541
    {s : State} {ps : AuthoredRowPairs540}
    (ok : compileDesugaredAuthoredVisible541 s.current.visible = some ps) :
    ExactAuthoredCompilation541 s ps := by
  intro m
  exact (mixed_literal_visible_list_compilation_is_exact_for_all_same_slot_observations541 ok m).trans
    (desugaring_each_view_preserves_exact_independent_same_slot_agreement541 m.assignment s.current.visible)

end Yulang.G21OriginalKind535
