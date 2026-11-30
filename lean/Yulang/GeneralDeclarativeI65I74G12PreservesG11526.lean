import Yulang.GeneralDeclarativeI65I74G12C420Compatibility526
import Yulang.GeneralDeclarativeI65I74G11DefaultBoundary525

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalDefault526

open GeneralDeclarativeI65 (AuthoredBodyFrame393)
open GeneralDictionaryAssociatedProvenance (Body lookup)
open GeneralDeclarations (Declaration Equation)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open OriginalExplicit525

theorem the_G12_writer_exactly_extends_the_G11_all_explicit_writer526
    {s : GeneralDeclarativeI65.State} {q : I72.Request}
    (f : AuthoredBodyFrame393 s q) (ident : f.decl.Identified) (writes : List Check408.Write) :
    produceExplicitWritesFromSyntax525 f ident = some writes ↔
      produceAuthoredOutputs526 f ident = some writes ∧ ∀ w ∈ writes, isExplicit525 w.body = true := by
  rw [source_derived_explicit_writer_is_exact_for_independent_scope_and_lexical_RHS525,
    output_tape_compiler_reflects_every_original_body_at_its_original_order526]
  constructor
  · rintro ⟨e,rfl⟩
    refine ⟨⟨fun i => ⟨.explicit (e i).written,(e i).source,(e i).plan,(e i).rhs,(e i).formed⟩,rfl⟩,?_⟩
    intro w fromList
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp fromList
    rfl
  · rintro ⟨⟨slots,rfl⟩,all⟩
    classical
    have atEach (i : Fin q.demand.outputs.length) : ∃ slot : ExplicitSyntaxSlot525 f i,
        slot.wire = (slots i).wire := by
      have ok : isExplicit525 (slots i).body = true :=
        all _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
      obtain ⟨eq,same⟩ := (explicit_body_test_iff_original_equation525 _).mp ok
      generalize h : slots i = slot at same ⊢
      obtain ⟨body,supply,plan,rhs,formed⟩ := slot
      change body = .explicit eq at same
      subst body
      exact ⟨⟨eq,supply,plan,rhs,formed⟩,rfl⟩
    let fields i := Classical.choose (atEach i)
    exact ⟨fields,congrArg List.ofFn (funext fun i => (Classical.choose_spec (atEach i)).symm)⟩

theorem adding_an_explicit_equation_for_a_different_name_preserves_the_actual_lookup526
    (roles : Roles.RoleDecls) (d : Declaration) (eq : Equation) (name : Nat)
    (different : eq.name ≠ name) :
    lookup roles {d with associated := eq :: d.associated} name = lookup roles d name := by
  unfold lookup
  simp [different]

theorem any_authored_explicit_equation_at_the_requested_name_excludes_even_a_valid_role_default526
    (roles : Roles.RoleDecls) (d : Declaration) (ident : d.Identified)
    (eq : Equation) (there : eq ∈ d.associated) (name : Nat) (matchName : eq.name = name) :
    lookup roles d name = some (.explicit eq) :=
  (GeneralDictionaryAssociatedProvenance.lookup_exact _ _ ident.2.2.1 _ _).mpr (.explicit eq there matchName)

end Yulang.GeneralDeclarativeI65.I72.OriginalDefault526
