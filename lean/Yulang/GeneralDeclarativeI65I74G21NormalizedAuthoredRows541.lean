import Yulang.GeneralDeclarativeI65I74G21DegenerateAuthoredRow541
import Yulang.GeneralDeclarativeI65I74G21DesugaredAuthoredCompiler541

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535
open GeneralDeclarativeI65 (State)
open GeneralNominalCommonBridge (Assignment)
open CommonNominalConstraints (ArgumentTerm)
open GeneralDeclarativeWitnessDeclaredState357 (AuthoredNominal Value evaluate)

def reduceKnownAuthoredRowArgument541 : ArgumentTerm Nat → ArgumentTerm Nat
  | .value t => .value t
  | .row r =>
    match readDegenerateAuthoredRow541 r with
    | some q => .row q.term
    | none => .row r

theorem reducing_a_known_authored_row_leaves_the_original_evaluated_argument_unchanged541
    (m : Assignment) (a : ArgumentTerm Nat) :
    evaluate m (reduceKnownAuthoredRowArgument541 a) = evaluate m a := by
  cases a with
  | value _ => rfl
  | row r =>
    cases h : readDegenerateAuthoredRow541 r with
    | none => simp only [reduceKnownAuthoredRowArgument541,h]
    | some q =>
      simp only [reduceKnownAuthoredRowArgument541,h]
      change Sum.inr (q.term.eval CommonNominalFullCarrier.model m) =
        Sum.inr (r.eval CommonNominalFullCarrier.model m)
      exact congrArg Sum.inr ((an_atomic_authored_row_term_evaluates_to_its_actual_row541 m q).trans
        (an_accepted_degenerate_authored_row_reduces_to_the_same_actual_row_in_every_model541 h m).symm)

def normalizeCheckedAuthoredArgument541 (a : ArgumentTerm Nat) : ArgumentTerm Nat :=
  reduceKnownAuthoredRowArgument541 (desugarAuthoredArgument541 a)

theorem the_two_proved_author_argument_preprocessors_are_exact_in_composition541
    (m : Assignment) (a : ArgumentTerm Nat) :
    evaluate m (normalizeCheckedAuthoredArgument541 a) = evaluate m a :=
  (reducing_a_known_authored_row_leaves_the_original_evaluated_argument_unchanged541 m _).trans
    (desugaring_authored_arguments_preserves_actual_values_and_rows541 m a)

def normalizeCheckedAuthoredView541 (v : AuthoredNominal) : AuthoredNominal :=
  {v with arguments := v.arguments.map normalizeCheckedAuthoredArgument541}

theorem the_original_stored_view_is_exactly_retained_when_known_rows_and_values_are_normalized541
    (m : Assignment) (v : AuthoredNominal) :
    authoredCanonicalValue540 m (normalizeCheckedAuthoredView541 v) = authoredCanonicalValue540 m v := by
  change Value.mk v.tag v.name ((v.arguments.map normalizeCheckedAuthoredArgument541).map (evaluate m)) =
    Value.mk v.tag v.name (v.arguments.map (evaluate m))
  apply congrArg (Value.mk v.tag v.name)
  rw [List.map_map]
  apply List.map_congr_left
  intro a _
  exact the_two_proved_author_argument_preprocessors_are_exact_in_composition541 m a

theorem the_combined_preprocessing_preserves_actual_same_place_agreement_both_ways541
    (m : Assignment) (vs : List AuthoredNominal) :
    AuthoredViewAgreement540 m (vs.map normalizeCheckedAuthoredView541) ↔ AuthoredViewAgreement540 m vs := by
  constructor
  · intro h a ha b hb same
    have actual := h (normalizeCheckedAuthoredView541 a) (List.mem_map.mpr ⟨a,ha,rfl⟩)
      (normalizeCheckedAuthoredView541 b) (List.mem_map.mpr ⟨b,hb,rfl⟩) same
    simpa only [the_original_stored_view_is_exactly_retained_when_known_rows_and_values_are_normalized541] using actual
  · intro h a ha b hb same
    obtain ⟨a',ha',rfl⟩ := List.mem_map.mp ha
    obtain ⟨b',hb',rfl⟩ := List.mem_map.mp hb
    rw [the_original_stored_view_is_exactly_retained_when_known_rows_and_values_are_normalized541,
      the_original_stored_view_is_exactly_retained_when_known_rows_and_values_are_normalized541]
    exact h a' ha' b' hb' same

def compileNormalizedAuthoredViews541 (vs : List AuthoredNominal) : Option AuthoredRowPairs540 :=
  compileMixedLiteralAuthoredVisible541 (vs.map normalizeCheckedAuthoredView541)

theorem compiled_known_singleton_rows_and_literal_values_are_exact_against_the_original_state541
    {s : State} {ps : AuthoredRowPairs540}
    (ok : compileNormalizedAuthoredViews541 s.current.visible = some ps) :
    ExactAuthoredCompilation541 s ps := by
  intro m
  exact (mixed_literal_visible_list_compilation_is_exact_for_all_same_slot_observations541 ok m).trans
    (the_combined_preprocessing_preserves_actual_same_place_agreement_both_ways541 m.assignment s.current.visible)

end Yulang.G21OriginalKind535
