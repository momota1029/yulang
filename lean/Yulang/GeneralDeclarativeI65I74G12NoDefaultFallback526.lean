import Yulang.GeneralDeclarativeI65I74G12TapeOrdinals526

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalDefault526

open GeneralDeclarativeI65 (AuthoredBodyFrame393)
open GeneralDeclarations (Equation)
open GeneralDeclarationPatterns (normalize)
open GeneralDeclarativeOutputs320 (bodyPattern)
open GeneralDictionaryAssociatedProvenance (Body)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)

theorem an_unbound_explicit_override_refuses_the_tape_instead_of_reopening_a_default526
    {s : GeneralDeclarativeI65.State} {q : I72.Request}
    (f : AuthoredBodyFrame393 s q) (id : f.decl.Identified)
    (i : Fin q.demand.outputs.length) (eq : Equation) (n : Nat)
    (written : eq ∈ f.decl.associated) (named : eq.name = q.demand.outputs[i].name)
    (occurs : n ∈ (normalize (bodyPattern (.explicit eq))).variables)
    (unbound : f.slots (.explicit eq) n = none) :
    produceAuthoredOutputs526 f id = none ∧
      ∀ writes, checkAuthoredOutputs526 f id writes = false := by
  have impossible (writes : List Check408.Write) (accepted : ExactAuthoredOutputTape526 f writes) : False := by
    obtain ⟨slot,_,byName⟩ := every_accepted_ordinal_uses_the_declaration_lookup_for_its_own_name526 id accepted i
    rw [any_authored_explicit_equation_at_the_requested_name_excludes_even_a_valid_role_default526
      (authoredRegistry s.current).roles f.decl id eq written _ named] at byName
    have body : slot.body = .explicit eq := (Option.some.inj byName).symm
    have sees : n ∈ (normalize (bodyPattern slot.body)).variables := body.symm ▸ occurs
    obtain ⟨_,reads⟩ := every_lexical_variable_in_a_bound_typed_tree_has_its_original_slot526 slot.rhs n sees
    rw [body,unbound] at reads
    cases reads
  constructor
  · cases emitted : produceAuthoredOutputs526 f id with
    | none => rfl
    | some writes =>
      exact False.elim (impossible writes
        ((output_tape_compiler_reflects_every_original_body_at_its_original_order526 f id writes).mp emitted))
  · intro writes
    cases checked : checkAuthoredOutputs526 f id writes with
    | false => rfl
    | true =>
      exact False.elim (impossible writes
        ((output_tape_checker_does_not_replace_a_body_name_target_or_output_position526 f id writes).mp checked))

theorem a_missing_positional_argument_cannot_be_replaced_by_a_default_zero_center526
    {s : GeneralDeclarativeI65.State} {q : I72.Request}
    {f : AuthoredBodyFrame393 s q} {i : Fin q.demand.outputs.length}
    (slot : AuthoredOutputSlot526 f i) (r name : Nat) (rhs : Roles.Term)
    (fromDefault : slot.body = .default r name rhs)
    (n : Nat) (occurs : n ∈ (normalize (bodyPattern slot.body)).variables)
    (missing : q.demand.arguments[n]? = none) : False := by
  obtain ⟨c,got,_⟩ :=
    (no_actual_same_name_explicit_formula_can_coexist_with_an_accepted_default526 f i slot r name rhs fromDefault).2 n occurs
  rw [missing] at got
  cases got

end Yulang.GeneralDeclarativeI65.I72.OriginalDefault526
