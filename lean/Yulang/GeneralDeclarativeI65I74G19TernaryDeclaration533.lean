import Yulang.GeneralDeclarativeI65I74G19TernaryEmission533
import Yulang.GeneralDeclarativeI65I74G19LexicalOrigin533
import Yulang.GeneralDeclarativeI65I74G19TernaryClass533

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 14000
set_option maxHeartbeats 4000000
namespace Yulang.MergedChild533.TernaryLiteral
open GeneralDeclarationPatterns
open GeneralDeclarations (Clause Declaration DeclarationChecked Checked)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralDeclarativeWitnessChecks349 (ids identified binds produced lexical output_only names scope_sound)
open GeneralDeclarativeWitnessSignature349 (checks checked_signature)

theorem three_actual_variables_are_strictly_smaller_under_every_finite_capture533 :
    StableSmaller parent.head three := by
  intro capture
  constructor
  · simp [parent,three,counted,substArgs,Pattern.subst,normalizeArgs,normalize,
      encodeArgs,Pattern.encode,Roles.argsSize,Roles.Term.size]
    omega
  · intro name
    simp [parent,three,counted,substArgs,Pattern.subst,normalizeArgs,normalize,
      encodeArgs,Pattern.encode,Roles.argsOccurrences,Roles.Term.occurrences]

private theorem readyParentCl (c : Clause) (inside : c ∈ parent.requirements) :
    CountsCovered parent.head c.arguments ∧ Smaller parent.head c.arguments ∧
      ConservativeSmaller parent.head c.arguments ∧ StableSmaller parent.head c.arguments := by
  change c ∈ [left,right,empty] at inside
  simp only [List.mem_cons,List.not_mem_nil,or_false] at inside
  rcases inside with rfl|rfl|rfl <;>
    exact ⟨⟨rfl,rfl⟩,(checkSmaller_exact ..).mp rfl,rfl,
      three_actual_variables_are_strictly_smaller_under_every_finite_capture533⟩

private theorem readyDeclaration533 (b : Bool) (d : Declaration)
    (member : d ∈ (authoredRegistry (core b).current).declarations)
    (sig : checks (environment b).source.roles d = true)
    (ii : ids d = true) (bb : binds d = true)
    (ll : lexical d = true) (nn : names d = true)
    (descent : ∀ c ∈ d.requirements, CountsCovered d.head c.arguments ∧
      Smaller d.head c.arguments ∧ ConservativeSmaller d.head c.arguments ∧ StableSmaller d.head c.arguments) :
    DeclarationChecked (authoredRegistry (core b).current).constructors
      (authoredRegistry (core b).current).roles d := by
  have cover : GeneralSourceMetadataDeclarations291.explicitCheck
      (authoredRegistry (core b).current)
      (GeneralSourceMetadataRows291.interpretation (environment b).source.snapshot) = true := by
    cases b <;> decide +kernel
  have coveredConstructors := GeneralNominalCenteredHeadWFSource.declaration_scoped
    ((GeneralSourceMetadataDeclarations291.explicit_exact ..).mp cover d member)
  exact ⟨checked_signature sig,identified ii,produced bb,output_only ll,scope_sound nn,coveredConstructors,
    fun c h => (descent c h).1,fun c h => (descent c h).2.1,
    fun c h => (descent c h).2.2.1,fun c h => (descent c h).2.2.2⟩

theorem old_authored_registry_checks_all_of_the_literal_ternary_declarations533 (b : Bool) :
    Checked (authoredRegistry (core b).current) := by
  refine ⟨by cases b <;> decide +kernel,?_⟩
  intro d original
  cases b
  · change d ∈ [parent,firstCandidate] at original
    simp only [List.mem_cons,List.not_mem_nil,or_false] at original
    rcases original with rfl|rfl
    · exact readyDeclaration533 false parent (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) readyParentCl
    · exact readyDeclaration533 false firstCandidate (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (fun _ h => (List.not_mem_nil h).elim)
  · change d ∈ [parent,firstCandidate,rivalCandidate] at original
    simp only [List.mem_cons,List.not_mem_nil,or_false] at original
    rcases original with rfl|rfl|rfl
    · exact readyDeclaration533 true parent (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) readyParentCl
    · exact readyDeclaration533 true firstCandidate (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (fun _ h => (List.not_mem_nil h).elim)
    · exact readyDeclaration533 true rivalCandidate (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (fun _ h => (List.not_mem_nil h).elim)

end Yulang.MergedChild533.TernaryLiteral
