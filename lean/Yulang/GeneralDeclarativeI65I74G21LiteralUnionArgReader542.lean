import Yulang.GeneralDeclarativeI65I74G21LiteralValueSyntax541
import Yulang.CommonNominalConstraints

namespace Yulang.G21OriginalKind535
open CommonNominalConstraints (ArgumentTerm)
open Core.PresenceGeneration (TyTerm RowTerm)

abbrev FullUnionViewPairs542 := List (RowTerm Nat × RowTerm Nat)

def literalUnionArgEval542 {V R : Type} (cv : TyTerm Nat → V) (cr : RowTerm Nat → R) :
    ArgumentTerm Nat → V ⊕ R
  | .value a => .inl (cv a)
  | .row a => .inr (cr a)

def compileFullUnionAuthoredArgs542 : List (ArgumentTerm Nat) → List (ArgumentTerm Nat) →
    Option FullUnionViewPairs542
  | [],[] => some []
  | .row a :: as, .row b :: bs => do
    let tail ← compileFullUnionAuthoredArgs542 as bs
    pure ((a,b)::tail)
  | .value a :: as, .value b :: bs =>
    if sameWrittenValue541 a b then compileFullUnionAuthoredArgs542 as bs else none
  | _,_ => none

theorem full_union_arguments_match_under_every_literal_evaluator542
    {as bs : List (ArgumentTerm Nat)} {pairs : FullUnionViewPairs542}
    (ok : compileFullUnionAuthoredArgs542 as bs = some pairs)
    {V R : Type} (cv : TyTerm Nat → V) (cr : RowTerm Nat → R) :
    (∀ p ∈ pairs, cr p.1 = cr p.2) ↔ as.map (literalUnionArgEval542 cv cr) = bs.map (literalUnionArgEval542 cv cr) := by
  induction as generalizing bs pairs with
  | nil =>
    cases bs with
    | nil => cases Option.some.inj ok; simp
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
          · have tail : compileFullUnionAuthoredArgs542 as bs = some pairs := by
              simpa only [compileFullUnionAuthoredArgs542,ite_eq_left same] using ok
            have syntactic := (same_written_value_checks_literal_source_identity_not_semantic_inclusion541 a b).mp same
            subst b
            simpa only [List.map_cons,List.cons.injEq,true_and] using ih tail
          · simp [compileFullUnionAuthoredArgs542,same] at ok
      | row a =>
        cases b with
        | value b => cases ok
        | row b =>
          unfold compileFullUnionAuthoredArgs542 at ok
          obtain ⟨ps,tail,finish⟩ := Option.bind_eq_some_iff.mp ok
          cases Option.some.inj finish
          simp only [List.map_cons,List.cons.injEq,literalUnionArgEval542,Sum.inr.injEq]
          rw [← ih tail]
          constructor
          · intro h
            exact ⟨h _ (List.Mem.head _),fun p mem => h p (List.Mem.tail _ mem)⟩
          · rintro ⟨hit,rest⟩ p mem
            rcases List.mem_cons.mp mem with same|next
            · cases same
              exact hit
            · exact rest p next

end Yulang.G21OriginalKind535
