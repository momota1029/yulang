import Yulang.GeneralDeclarativeI65I74G21CheckedVisibleValueEquality544

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535
open GeneralDeclarativeI65 (Model)
open CommonNominalConstraints (ArgumentTerm)
open GeneralDeclarativeWitnessDeclaredState357 (AuthoredNominal Value evaluate)

def compileNestedVisibleArgs544 : List (ArgumentTerm Nat) → List (ArgumentTerm Nat) →
    Option FullUnionViewPairs542
  | [],[] => some []
  | .row a :: as, .row b :: bs => do
    let tail ← compileNestedVisibleArgs544 as bs
    pure ((a,b)::tail)
  | .value a :: as, .value b :: bs => do
    let head ← readNestedVisibleEq544 a b
    let tail ← compileNestedVisibleArgs544 as bs
    pure (head++tail)
  | _,_ => none

private theorem visible_pairs_list_append544 (m : AuthoredAssignment541) (head tail : FullUnionViewPairs542) :
    FullUnionPairsHold542 m (head++tail) ↔
      FullUnionPairsHold542 m head ∧ FullUnionPairsHold542 m tail := by
  constructor
  · intro both
    exact ⟨fun p hm => both p (List.mem_append_left _ hm),fun p hm => both p (List.mem_append_right _ hm)⟩
  · rintro ⟨l,r⟩ x hm
    exact (List.mem_append.mp hm).elim (l x) (r x)

theorem nested_visible_mixed_arguments_compare_the_original_evaluated_arguments544
    {as bs : List (ArgumentTerm Nat)} {pairs : FullUnionViewPairs542}
    (checked : compileNestedVisibleArgs544 as bs = some pairs) (m : AuthoredAssignment541) :
    FullUnionPairsHold542 m pairs ↔ as.map (evaluate m) = bs.map (evaluate m) := by
  induction as generalizing bs pairs with
  | nil =>
    cases bs with
    | nil => cases Option.some.inj checked; simp [FullUnionPairsHold542]
    | cons b bs => cases checked
  | cons a as ih =>
    cases bs with
    | nil => cases a <;> cases checked
    | cons b bs =>
      cases a with
      | value a =>
        cases b with
        | row b => cases checked
        | value b =>
          unfold compileNestedVisibleArgs544 at checked
          obtain ⟨hd,readHead,rest⟩ := Option.bind_eq_some_iff.mp checked
          obtain ⟨tl,readTail,done⟩ := Option.bind_eq_some_iff.mp rest
          cases Option.some.inj done
          rw [visible_pairs_list_append544,ih readTail,nested_visible_value_reader_is_exact_in_every_original_assignment544 readHead]
          simp [evaluate,sameActualAuthoredValue544]
      | row a =>
        cases b with
        | value b => cases checked
        | row b =>
          unfold compileNestedVisibleArgs544 at checked
          obtain ⟨tl,readTail,done⟩ := Option.bind_eq_some_iff.mp checked
          cases Option.some.inj done
          change FullUnionPairsHold542 m ([(a,b)]++tl) ↔ _
          have one : sameActualAuthoredRow544 a b m ↔ FullUnionPairsHold542 m [(a,b)] := (oneVisibleRow544 a b).exact m
          rw [visible_pairs_list_append544,ih readTail,← one]
          simp [evaluate,sameActualAuthoredRow544]

def compileNestedVisiblePair544 (a b : AuthoredNominal) : Option FullUnionViewPairs542 :=
  if a.place = b.place then
    if a.tag = b.tag ∧ a.name = b.name then
      compileNestedVisibleArgs544 a.arguments b.arguments
    else none
  else some []

theorem nested_visible_pair_checks_original_equality_only_at_a_common_place544
    {a b : AuthoredNominal} {ps : FullUnionViewPairs542}
    (ok : compileNestedVisiblePair544 a b = some ps) (m : AuthoredAssignment541) :
    FullUnionPairsHold542 m ps ↔ (a.place = b.place →
      authoredCanonicalValue540 m a = authoredCanonicalValue540 m b) := by
  by_cases same : a.place = b.place
  · by_cases headers : a.tag = b.tag ∧ a.name = b.name
    · have accepted : compileNestedVisibleArgs544 a.arguments b.arguments = some ps := by
        simpa only [compileNestedVisiblePair544,ite_eq_left same,ite_eq_left headers] using ok
      rw [nested_visible_mixed_arguments_compare_the_original_evaluated_arguments544 accepted m]
      constructor
      · intro args _
        simp only [authoredCanonicalValue540,headers.1,headers.2,args]
      · intro h
        exact congrArg Value.arguments (h same)
    · simp [compileNestedVisiblePair544,same,headers] at ok
  · have eq : [] = ps := Option.some.inj
      (by simpa only [compileNestedVisiblePair544,ite_eq_right same] using ok)
    cases eq
    simp [FullUnionPairsHold542,same]

def compileNestedVisible544 (vs : List AuthoredNominal) : Option FullUnionViewPairs542 :=
  collectFullUnionPairs542 (fun a => collectFullUnionPairs542 (compileNestedVisiblePair544 a) vs) vs

theorem nested_visible_reader_iff_original_assignment_same_place_agreement544
    {vs : List AuthoredNominal} {pairs : FullUnionViewPairs542}
    (ready : compileNestedVisible544 vs = some pairs) (m : Model) :
    FullUnionPairsHold542 m.assignment pairs ↔ AuthoredViewAgreement540 m.assignment vs := by
  exact collect_full_union_pairs_is_exact542 ready m
    (fun a => ∀ b ∈ vs, a.place = b.place → authoredCanonicalValue540 m.assignment a =
      authoredCanonicalValue540 m.assignment b) (fun a _ ps done =>
        collect_full_union_pairs_is_exact542 done m _
          (fun _ _ _ good => nested_visible_pair_checks_original_equality_only_at_a_common_place544 good m.assignment))

end Yulang.G21OriginalKind535
