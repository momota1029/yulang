import Yulang.GeneralDeclarativeI65I74G21LiteralValueSyntax541
import Yulang.GeneralDeclarativeI65I74G21AuthoredVisibleCore540

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535
open GeneralDeclarativeI65 (Model)
open CommonNominalConstraints (ArgumentTerm)
open GeneralDeclarativeWitnessDeclaredState357 (AuthoredNominal Value Views Seen evaluate)

def compileMixedLiteralAuthoredArgs541 : List (ArgumentTerm Nat) → List (ArgumentTerm Nat) →
    Option AuthoredRowPairs540
  | [],[] => some []
  | .row a :: as, .row b :: bs => do
    let x ← readVisibleRowPoint540 a
    let y ← readVisibleRowPoint540 b
    let tail ← compileMixedLiteralAuthoredArgs541 as bs
    pure ((x,y)::tail)
  | .value a :: as, .value b :: bs =>
    if sameWrittenValue541 a b then compileMixedLiteralAuthoredArgs541 as bs else none
  | _,_ => none

theorem mixed_literal_argument_compilation_is_exact_in_the_actual_assignment541
    {as bs : List (ArgumentTerm Nat)} {pairs : AuthoredRowPairs540}
    (ok : compileMixedLiteralAuthoredArgs541 as bs = some pairs) (m : Model) :
    RowArgPairsHold540 m pairs ↔ as.map (evaluate m.assignment) = bs.map (evaluate m.assignment) := by
  induction as generalizing bs pairs with
  | nil =>
    cases bs with
    | nil => cases Option.some.inj ok; simp [RowArgPairsHold540]
    | cons b bs => cases ok
  | cons a as ih =>
    cases bs with
    | nil => cases a <;> cases ok
    | cons b bs =>
      cases a with
      | value a =>
        cases b with
        | row b => cases ok
        | value b =>
          by_cases same : sameWrittenValue541 a b = true
          · have tail : compileMixedLiteralAuthoredArgs541 as bs = some pairs := by
              simpa only [compileMixedLiteralAuthoredArgs541,ite_eq_left same] using ok
            have syntactic := (same_written_value_checks_literal_source_identity_not_semantic_inclusion541 a b).mp same
            subst b
            simpa only [List.map_cons,List.cons.injEq,true_and] using ih tail
          · simp [compileMixedLiteralAuthoredArgs541,same] at ok
      | row a =>
        cases b with
        | value b => cases ok
        | row b =>
          unfold compileMixedLiteralAuthoredArgs541 at ok
          obtain ⟨x,aRead,rest⟩ := Option.bind_eq_some_iff.mp ok
          obtain ⟨y,bRead,rest⟩ := Option.bind_eq_some_iff.mp rest
          obtain ⟨ps,tail,finish⟩ := Option.bind_eq_some_iff.mp rest
          cases Option.some.inj finish
          rw [read_visible_row_point_never_erases_a_join540.mp aRead,
            read_visible_row_point_never_erases_a_join540.mp bRead]
          simp only [List.map_cons,List.cons.injEq,evaluating_a_compiled_unary_authored_row_is_its_exact_old_row540,Sum.inr.injEq]
          rw [← ih tail]
          constructor
          · intro h
            exact ⟨h _ (List.Mem.head _),fun p mem => h p (List.Mem.tail _ mem)⟩
          · rintro ⟨hit,rest⟩ p mem
            rcases List.mem_cons.mp mem with same|next
            · cases same
              exact hit
            · exact rest p next

def compileMixedLiteralAuthoredPair541 (a b : AuthoredNominal) : Option AuthoredRowPairs540 :=
  if a.place = b.place then
    if a.tag = b.tag ∧ a.name = b.name then
      compileMixedLiteralAuthoredArgs541 a.arguments b.arguments
    else none
  else some []

theorem mixed_literal_same_slot_compilation_requires_the_actual_whole_value541
    {a b : AuthoredNominal} {ps : AuthoredRowPairs540}
    (ok : compileMixedLiteralAuthoredPair541 a b = some ps) (m : Model) :
    RowArgPairsHold540 m ps ↔ (a.place = b.place →
      authoredCanonicalValue540 m.assignment a = authoredCanonicalValue540 m.assignment b) := by
  by_cases same : a.place = b.place
  · by_cases headers : a.tag = b.tag ∧ a.name = b.name
    · have accepted : compileMixedLiteralAuthoredArgs541 a.arguments b.arguments = some ps := by
        simpa only [compileMixedLiteralAuthoredPair541,ite_eq_left same,ite_eq_left headers] using ok
      rw [mixed_literal_argument_compilation_is_exact_in_the_actual_assignment541 accepted m]
      constructor
      · intro args _
        simp only [authoredCanonicalValue540,headers.1,headers.2,args]
      · intro h
        exact congrArg Value.arguments (h same)
    · simp [compileMixedLiteralAuthoredPair541,same,headers] at ok
  · have eq : [] = ps := Option.some.inj
      (by simpa only [compileMixedLiteralAuthoredPair541,ite_eq_right same] using ok)
    cases eq
    simp [RowArgPairsHold540,same]

def compileMixedLiteralAuthoredVisible541 (vs : List AuthoredNominal) : Option AuthoredRowPairs540 :=
  collectAuthoredPairs540 (fun a => collectAuthoredPairs540 (compileMixedLiteralAuthoredPair541 a) vs) vs

theorem mixed_literal_visible_list_compilation_is_exact_for_all_same_slot_observations541
    {vs : List AuthoredNominal} {pairs : AuthoredRowPairs540}
    (ok : compileMixedLiteralAuthoredVisible541 vs = some pairs) (m : Model) :
    RowArgPairsHold540 m pairs ↔ AuthoredViewAgreement540 m.assignment vs := by
  exact collecting_compiled_pairs_neither_drops_nor_invents_a_row_constraint540 ok m
    (fun a => ∀ b ∈ vs, a.place = b.place → authoredCanonicalValue540 m.assignment a =
      authoredCanonicalValue540 m.assignment b) (fun a _ ps done =>
        collecting_compiled_pairs_neither_drops_nor_invents_a_row_constraint540 done m _
          (fun _ _ _ good => mixed_literal_same_slot_compilation_requires_the_actual_whole_value541 good m))

theorem mixed_literal_row_obligations_are_exactly_realizability_of_the_original_stored_views541
    {vs : List AuthoredNominal} {pairs : AuthoredRowPairs540}
    (ok : compileMixedLiteralAuthoredVisible541 vs = some pairs) (m : Model) :
    RowArgPairsHold540 m pairs ↔ ∃ v : Views, ∀ a ∈ vs, Seen m.assignment v a := by
  rw [mixed_literal_visible_list_compilation_is_exact_for_all_same_slot_observations541 ok m]
  exact (any_finite_authored_view_list_admits_an_actual_view_table_exactly_when_same_place_values_agree540
    m.assignment vs).symm

end Yulang.G21OriginalKind535
