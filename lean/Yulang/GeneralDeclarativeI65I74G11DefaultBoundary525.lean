import Yulang.GeneralDeclarativeI65I74G11SyntaxReflection525

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525

open GeneralDeclarativeI65 (AuthoredBodyFrame393)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralDictionaryAssociatedProvenance (lookup lookup_exact)
open ResidualScope508 (decodeRowWrite509)
open RetainedFull445 (FullProblem)

/-- This is a domain boundary, not a new language rejection.
The G11 writer may not silently discard a request served by a default. -/
theorem an_actual_requested_default_is_not_an_empty_explicit_write_slot525
    {s : GeneralDeclarativeI65.State} {q : I72.Request} (f : AuthoredBodyFrame393 s q)
    (ident : f.decl.Identified) (i : Fin q.demand.outputs.length) (role name : Nat) (rhs : Roles.Term)
    (defaultAt : lookup (authoredRegistry s.current).roles f.decl q.demand.outputs[i].name =
      some (.default role name rhs)) :
    produceExplicitWritesFromSyntax525 f ident = none := by
  cases got : produceExplicitWritesFromSyntax525 f ident with
  | none => rfl
  | some writes =>
    obtain ⟨out,_⟩ := (source_derived_explicit_writer_is_exact_for_independent_scope_and_lexical_RHS525
      f ident writes).mp got
    have atSame := (lookup_exact _ _ ident.2.2.1 _ _).mpr (out i).source
    cases Option.some.inj (defaultAt.symm.trans atSame)

theorem the_old_all_explicit_tape_also_does_not_skip_a_real_default525
    {p : FullProblem} (f : AuthoredBodyFrame393 p.old.state.core p.old.root) (ident : f.decl.Identified)
    (i : Fin p.old.root.demand.outputs.length) (role name : Nat) (rhs : Roles.Term)
    (defaultAt : lookup (authoredRegistry p.old.state.core.current).roles f.decl p.old.root.demand.outputs[i].name =
      some (.default role name rhs)) :
    produceExplicitRows525 f ident = none := by
  cases got : produceExplicitRows525 f ident with
  | none => rfl
  | some rows =>
    have actual := (explicit_producer_has_every_original_slot_once_and_only_in_its_actual_order525 f ident rows).mp got
    have yes := previous_explicit_atlas_cannot_supply_a_different_encoding_or_change_any_target525 f ident actual
    rw [an_actual_requested_default_is_not_an_empty_explicit_write_slot525 f ident i role name rhs defaultAt] at yes
    cases yes

end Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525
