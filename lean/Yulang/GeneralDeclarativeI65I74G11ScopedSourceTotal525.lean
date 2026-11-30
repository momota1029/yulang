import Yulang.GeneralDeclarativeI65I74G11SyntaxReflection525

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525

open GeneralDeclarativeI65 (AuthoredBodyFrame393 B6MixedRhs401 exact_mixed_names_are_substitutable401)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralDeclarationPatterns (normalize)
open GeneralDeclarations (Equation)
open GeneralDictionaryAssociatedProvenance (Supplies)

private theorem reading_a_present_mapped_original_name525 {α : Type} (assign : Nat → α)
    (names : List Nat) (key : Nat) (inScope : key ∈ names) :
    (names.map fun j => (j,assign j)).lookup key = some (assign key) := by
  induction names with
  | nil => cases inScope
  | cons a rest ih =>
    by_cases equal : key = a
    · subst a
      simp
    · have later := (List.mem_cons.mp inScope).resolve_left equal
      simp only [List.map_cons,List.lookup,beq_eq_false_iff_ne.mpr equal,ih later]

def AllOriginalOutputsHaveScopedTypedExplicitSyntax525 {s : GeneralDeclarativeI65.State} {q : I72.Request}
    (f : AuthoredBodyFrame393 s q) : Prop :=
  ∀ i : Fin q.demand.outputs.length,
    ∃ eq : Equation, eq ∈ f.decl.associated ∧ eq.name = q.demand.outputs[i].name ∧
      Nonempty (B6MixedRhs401 s false (normalize eq.rhs))

theorem every_original_explicit_equation_with_a_typed_plan_has_all_its_lexical_captures_from_actual_scope525
    {s : GeneralDeclarativeI65.State} {q : I72.Request} (f : AuthoredBodyFrame393 s q) (scope : f.decl.Scoped)
    (i : Fin q.demand.outputs.length) (eq : Equation) (present : eq ∈ f.decl.associated)
    (named : eq.name = q.demand.outputs[i].name) (typed : B6MixedRhs401 s false (normalize eq.rhs)) :
    Nonempty (ExplicitSyntaxSlot525 f i) := by
  have someSlot : ∀ n ∈ (normalize eq.rhs).variables, (f.slots (.explicit eq) n).isSome = true := by
    intro n found
    have belongs := List.mem_append.mpr (scope.2.1 eq present n found)
    have read := reading_a_present_mapped_original_name525 f.names.input _ n belongs
    change ((f.decl.inputNames ++ f.decl.outputNames).map (fun n => (n,f.names.input n))).lookup n = _ at read
    simp only [AuthoredBodyFrame393.slots,AuthoredBodyFrame393.captures,read,Option.isSome]
  obtain ⟨tree,formed⟩ := exact_mixed_names_are_substitutable401 (f.slots (.explicit eq)) typed someSlot
  exact ⟨⟨eq,.explicit eq present named,typed,tree,formed⟩⟩

theorem for_a_scoped_frame_exact_explicit_source_compilation_needs_no_supplied_lexical_witnesses525
    {s : GeneralDeclarativeI65.State} {q : I72.Request} (f : AuthoredBodyFrame393 s q)
    (ident : f.decl.Identified) (scope : f.decl.Scoped) :
    (produceExplicitWritesFromSyntax525 f ident).isSome = true ↔
      AllOriginalOutputsHaveScopedTypedExplicitSyntax525 f := by
  constructor
  · intro h
    obtain ⟨writes,run⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨all,_⟩ := (source_derived_explicit_writer_is_exact_for_independent_scope_and_lexical_RHS525 f ident writes).mp run
    intro i
    have supplied := (all i).source
    cases supplied with
    | explicit _ present named => exact ⟨(all i).written,present,named,⟨(all i).plan⟩⟩
  · intro total
    classical
    have each (i : Fin q.demand.outputs.length) : Nonempty (ExplicitSyntaxSlot525 f i) := by
      obtain ⟨eq,present,named,⟨plan⟩⟩ := total i
      exact every_original_explicit_equation_with_a_typed_plan_has_all_its_lexical_captures_from_actual_scope525
        f scope i eq present named plan
    let all i := Classical.choice (each i)
    let writes := List.ofFn fun i => (all i).wire
    have run := (source_derived_explicit_writer_is_exact_for_independent_scope_and_lexical_RHS525 f ident writes).mpr
      ⟨all,rfl⟩
    simp [run]

end Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525
