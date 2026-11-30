import Yulang.GeneralDeclarativeI65I74G12FixedProof526
import Yulang.GeneralDeclarativeI65I74G11ScopedSourceTotal525

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalDefault526

open GeneralDeclarativeI65 (AuthoredBodyFrame393 B6MixedRhs401
  exact_mixed_names_are_substitutable401 default_positions_from_authored_role_decl399)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralDeclarativeWitnessClassifyVariance357 (DeclarationReady)
open GeneralDeclarativeOutputs320 (bodyPattern)
open GeneralDeclarationPatterns (normalize)
open GeneralDictionaryAssociatedProvenance (Body Supplies)
open OriginalExplicit525 (every_original_explicit_equation_with_a_typed_plan_has_all_its_lexical_captures_from_actual_scope525)

def AllAuthoredOutputsHaveB6Syntax526 {s : GeneralDeclarativeI65.State} {q : I72.Request}
    (f : AuthoredBodyFrame393 s q) : Prop :=
  ∀ i : Fin q.demand.outputs.length, ∃ b : Body,
    Supplies (authoredRegistry s.current).roles f.decl q.demand.outputs[i].name b ∧
    Nonempty (B6MixedRhs401 s false (normalize (bodyPattern b)))

theorem scoped_authored_default_uses_only_original_arguments_and_requires_no_lexical_witness526
    {s : GeneralDeclarativeI65.State} {q : I72.Request} (f : AuthoredBodyFrame393 s q)
    (ready : DeclarationReady (authoredRegistry s.current) f.decl)
    (arity : q.demand.arguments.length = f.decl.head.length)
    (i : Fin q.demand.outputs.length) (b : Body)
    (source : Supplies (authoredRegistry s.current).roles f.decl q.demand.outputs[i].name b)
    (typed : B6MixedRhs401 s false (normalize (bodyPattern b))) :
    Nonempty (AuthoredOutputSlot526 f i) := by
  cases source with
  | explicit eq present name =>
    obtain ⟨slot⟩ := every_original_explicit_equation_with_a_typed_plan_has_all_its_lexical_captures_from_actual_scope525
      f ready.scopeOK i eq present name typed
    exact ⟨⟨.explicit slot.written,slot.source,slot.plan,slot.rhs,slot.formed⟩⟩
  | default rhs absent actual =>
    have hasSlot : ∀ n ∈ (normalize (bodyPattern (.default f.decl.role q.demand.outputs[i].name rhs))).variables,
        (f.slots (.default f.decl.role q.demand.outputs[i].name rhs) n).isSome = true := by
      intro n occurs
      have range := default_positions_from_authored_role_decl399 s f.decl.role _ rhs actual n occurs
      have inside : n < q.demand.arguments.length := by
        rw [arity,ready.signature.1]
        exact range
      simp [AuthoredBodyFrame393.slots,List.getElem?_eq_getElem inside]
    obtain ⟨tree,formed⟩ := exact_mixed_names_are_substitutable401 _ typed hasSlot
    exact ⟨⟨_,.default rhs absent actual,typed,tree,formed⟩⟩

theorem actual_ready_frame_produces_every_output_iff_the_original_suppliers_have_typed_syntax526
    {s : GeneralDeclarativeI65.State} {q : I72.Request} (f : AuthoredBodyFrame393 s q)
    (ready : DeclarationReady (authoredRegistry s.current) f.decl)
    (arity : q.demand.arguments.length = f.decl.head.length) :
    (produceAuthoredOutputs526 f ready.identified).isSome = true ↔ AllAuthoredOutputsHaveB6Syntax526 f := by
  constructor
  · intro yes
    obtain ⟨writes,emitted⟩ := Option.isSome_iff_exists.mp yes
    obtain ⟨out,_⟩ := (output_tape_compiler_reflects_every_original_body_at_its_original_order526 ..).mp emitted
    exact fun i => ⟨(out i).body,(out i).origin,⟨(out i).plan⟩⟩
  · intro sources
    classical
    have slots : ∀ i, Nonempty (AuthoredOutputSlot526 f i) := by
      intro i
      obtain ⟨b,supply,⟨plan⟩⟩ := sources i
      exact scoped_authored_default_uses_only_original_arguments_and_requires_no_lexical_witness526
        f ready arity i b supply plan
    let all i := Classical.choice (slots i)
    let table := List.ofFn fun i => (all i).wire
    exact Option.isSome_iff_exists.mpr ⟨table,
      (output_tape_compiler_reflects_every_original_body_at_its_original_order526 f ready.identified table).mpr
        ⟨all,rfl⟩⟩

end Yulang.GeneralDeclarativeI65.I72.OriginalDefault526
