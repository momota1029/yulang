import Yulang.GeneralDeclarativeI65I74G21OriginalVisibleValueAnchor544

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535
open Core.PresenceGeneration (TyTerm RowTerm CompTerm)
open GeneralDeclarativeWitnessDeclaredState357 (AuthoredNominal Value evaluate)
open CommonNominalConstraints (ArgumentTerm)

def visibleAnchorSubstitution544 (n : Nat) (rhs : TyTerm Nat) (x : Nat) : CompTerm Nat :=
  ⟨if x = n then rhs else .var x,.var x⟩

theorem the_enforced_value_anchor_rewrite_has_the_same_actual_term_and_does_not_rewrite_row_names544
    (n : Nat) (rhs : TyTerm Nat) (m : AuthoredAssignment541)
    (holds : sameActualAuthoredValue544 (.var n) rhs m) (t : TyTerm Nat) :
    (t.subst (visibleAnchorSubstitution544 n rhs)).eval CommonNominalFullCarrier.model m =
      t.eval CommonNominalFullCarrier.model m := by
  rw [TyTerm.eval_subst]
  have h : (fun x => (visibleAnchorSubstitution544 n rhs x).eval CommonNominalFullCarrier.model m) = m := by
    funext x
    by_cases eq : x = n
    · subst x
      simp only [visibleAnchorSubstitution544,CompTerm.eval,RowTerm.eval,↓reduceIte]
      change (rhs.eval CommonNominalFullCarrier.model m,(m n).2) = m n
      exact Prod.ext holds.symm rfl
    · simp [visibleAnchorSubstitution544,eq,CompTerm.eval,TyTerm.eval,RowTerm.eval]
  rw [h]

def rewriteAnchorVisibleArgument544 (n : Nat) (rhs : TyTerm Nat) : ArgumentTerm Nat → ArgumentTerm Nat
  | .value t => .value (t.subst (visibleAnchorSubstitution544 n rhs))
  | .row r => .row r

def rewriteAnchorVisible544 (n : Nat) (rhs : TyTerm Nat) (a : AuthoredNominal) : AuthoredNominal :=
  {a with arguments := a.arguments.map (rewriteAnchorVisibleArgument544 n rhs)}

theorem an_enforced_original_value_anchor_does_not_change_an_actual_visible_value544
    (n : Nat) (rhs : TyTerm Nat) (m : AuthoredAssignment541)
    (holds : sameActualAuthoredValue544 (.var n) rhs m) (a : AuthoredNominal) :
    authoredCanonicalValue540 m (rewriteAnchorVisible544 n rhs a) = authoredCanonicalValue540 m a := by
  have q (arg : ArgumentTerm Nat) : evaluate m (rewriteAnchorVisibleArgument544 n rhs arg) = evaluate m arg := by
    cases arg with
    | row r => rfl
    | value t =>
      simp [evaluate,rewriteAnchorVisibleArgument544,
        the_enforced_value_anchor_rewrite_has_the_same_actual_term_and_does_not_rewrite_row_names544
          n rhs m holds t]
  simp only [authoredCanonicalValue540,rewriteAnchorVisible544,List.map_map]
  have f : evaluate m ∘ rewriteAnchorVisibleArgument544 n rhs = evaluate m := funext q
  rw [f]

theorem anchored_rewritten_view_agreement_matches_the_original_view_agreement_whenever_the_value_anchor_holds544
    (n : Nat) (rhs : TyTerm Nat) (m : AuthoredAssignment541)
    (holds : sameActualAuthoredValue544 (.var n) rhs m) (vs : List AuthoredNominal) :
    AuthoredViewAgreement540 m (vs.map (rewriteAnchorVisible544 n rhs)) ↔ AuthoredViewAgreement540 m vs := by
  have preserve := an_enforced_original_value_anchor_does_not_change_an_actual_visible_value544 n rhs m holds
  constructor
  · intro agree a ha b hb same
    have e := agree _ (List.mem_map_of_mem ha) _ (List.mem_map_of_mem hb) same
    simpa only [preserve] using e
  · intro agree a ha b hb same
    obtain ⟨u,hu,ue⟩ := List.mem_map.mp ha
    obtain ⟨v,hv,ve⟩ := List.mem_map.mp hb
    subst a
    subst b
    simpa only [preserve] using agree u hu v hv same

def compileAnchoredOriginalVisible544 (vs : List AuthoredNominal) (i j k : Nat) : Option MixedVisibleData544 := do
  let (n,rhs) ← readOriginalValueAnchor544 vs i j k
  let data ← compileFirstAnchorVisible544 (vs.map (rewriteAnchorVisible544 n rhs))
  pure (data.1,(.var n,rhs)::data.2)

theorem checked_enforced_anchor_compilation_is_exact_without_assuming_extra_original_value_equalities544
    {vs : List AuthoredNominal} {i j k : Nat} {data : MixedVisibleData544}
    (found : compileAnchoredOriginalVisible544 vs i j k = some data) :
    (∀ m, MixedVisibleMeaning544 m data ↔ AuthoredViewAgreement540 m vs) ∧
    (∀ p ∈ data.2, visibleValueEqRowIndependent544 p) := by
  unfold compileAnchoredOriginalVisible544 at found
  obtain ⟨⟨n,rhs⟩,read,rest⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨p,ready,result⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj result
  have old := first_anchor_visible_compilation_checks_every_original_pair_even_without_reading_every_pair544 ready
  refine ⟨fun m => ?_,?_⟩
  · constructor
    · rintro ⟨rowH,valueH⟩
      have eq : sameActualAuthoredValue544 (.var n) rhs m := valueH _ (List.Mem.head _)
      apply (anchored_rewritten_view_agreement_matches_the_original_view_agreement_whenever_the_value_anchor_holds544 n rhs m eq vs).mp
      exact (old.1 m).mp ⟨rowH,fun q mem => valueH q (List.Mem.tail _ mem)⟩
    · intro initial
      have eq := an_original_visible_value_anchor_is_entailed_by_actual_same_place_values544 read m initial
      have part := (old.1 m).mpr
        ((anchored_rewritten_view_agreement_matches_the_original_view_agreement_whenever_the_value_anchor_holds544 n rhs m eq vs).mpr initial)
      refine ⟨part.1,?_⟩
      intro q mem
      rcases List.mem_cons.mp mem with rfl|mem
      · exact eq
      · exact part.2 q mem
  · intro q mem
    rcases List.mem_cons.mp mem with rfl|mem
    · exact ⟨rfl,a_read_value_anchor_requires_no_written_row_variable544 read⟩
    · exact old.2 q mem

end Yulang.G21OriginalKind535
