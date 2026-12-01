import Yulang.GeneralDeclarativeI65I74G11CompileAtlas525

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525

open GeneralDeclarativeI65 (AuthoredBodyFrame393 NamedMixedOutput401 B6MixedRhs401 NamedMixedTree401
 substituteMixedRhs401 instantiateName401 evaluateMixedRhs401 sourceRead401 actualNamedMixedRead401)
open GeneralDeclarationPatterns (normalize)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralDeclarativeOutputs320 (bodyPattern)
open GeneralDictionaryAssociatedProvenance (Body Supplies)
open ResidualScope508 (decodeRowWrite509)

structure ExplicitSyntaxSlot525 {s : GeneralDeclarativeI65.State} {q : I72.Request}
    (f : AuthoredBodyFrame393 s q) (i : Fin q.demand.outputs.length) where
  written : GeneralDeclarations.Equation
  source : Supplies (authoredRegistry s.current).roles f.decl q.demand.outputs[i].name (.explicit written)
  plan : B6MixedRhs401 s false (normalize written.rhs)
  rhs : NamedMixedTree401 s (f.slots (.explicit written)) false (normalize written.rhs)
  formed : substituteMixedRhs401 (instantiateName401 (f.slots (.explicit written))) plan = some rhs

def ExplicitSyntaxSlot525.wire {s q f i} (slot : @ExplicitSyntaxSlot525 s q f i) : Check408.Write :=
  ⟨q.occurrence,f.ordinal,i.val,q.demand.outputs[i],.explicit slot.written,Check408.encodeRhs slot.rhs⟩

def IndependentExplicitSource525 {s : GeneralDeclarativeI65.State} {q : I72.Request}
    (f : AuthoredBodyFrame393 s q) (writes : List Check408.Write) : Prop :=
  ∃ (slots : ∀ i : Fin q.demand.outputs.length, ExplicitSyntaxSlot525 f i),
    writes = List.ofFn fun i => (slots i).wire

def citeOriginalSyntax525 {s : GeneralDeclarativeI65.State} {q : I72.Request}
    {f : AuthoredBodyFrame393 s q} {i : Fin q.demand.outputs.length}
    (ident : f.decl.Identified) (slot : ExplicitSyntaxSlot525 f i) :
    NamedMixedOutput401 (sourceExplicitAtlas525 f) f i :=
  ⟨.explicit slot.written,slot.source,slot.plan,
    a_typed_explicit_plan_replays_at_the_same_compiled_source_atlas_slot525
      f ident i slot.written slot.source slot.plan,slot.rhs,slot.formed⟩

theorem source_derived_explicit_writer_is_exact_for_independent_scope_and_lexical_RHS525
    {s : GeneralDeclarativeI65.State} {q : I72.Request}
    (f : AuthoredBodyFrame393 s q) (ident : f.decl.Identified) (writes : List Check408.Write) :
    produceExplicitWritesFromSyntax525 f ident = some writes ↔ IndependentExplicitSource525 f writes := by
  constructor
  · intro h
    obtain ⟨rows,read,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨out,explicit,rfl⟩ :=
      (explicit_producer_has_every_original_slot_once_and_only_in_its_actual_order525
        (p := sourceExplicitProblem525 f) f ident rows).mp read
    classical
    have every (i : Fin q.demand.outputs.length) :
        ∃ slot : ExplicitSyntaxSlot525 f i,
          slot.wire = decodeRowWrite509 (⟨q,f,i,out i⟩ : RetainedEquation (sourceExplicitProblem525 f).old.state) := by
      obtain ⟨written,body⟩ := explicit i
      generalize h : out i = one at body ⊢
      cases one with
      | mk b supplied plan atlas rhs formed =>
        change b = .explicit written at body
        subst b
        exact ⟨⟨written,supplied,plan,rhs,formed⟩,rfl⟩
    let slots i := Classical.choose (every i)
    refine ⟨slots,?_⟩
    simp only [List.map_ofFn]
    exact congrArg List.ofFn (funext fun i => (Classical.choose_spec (every i)).symm)
  · rintro ⟨slots,rfl⟩
    let outs (i : Fin q.demand.outputs.length) := citeOriginalSyntax525 ident (slots i)
    let rows : List (RetainedEquation (sourceExplicitProblem525 f).old.state) :=
      List.ofFn fun i => ⟨q,f,i,outs i⟩
    have exactRows : ExactExplicitRows525 (p := sourceExplicitProblem525 f) f rows :=
      ⟨outs,fun i => ⟨(slots i).written,rfl⟩,rfl⟩
    have h := (explicit_producer_has_every_original_slot_once_and_only_in_its_actual_order525
      (p := sourceExplicitProblem525 f) f ident rows).mpr exactRows
    unfold produceExplicitWritesFromSyntax525
    rw [h]
    simp only [Option.map_some,rows,List.map_ofFn]
    rfl

theorem every_independent_explicit_syntax_slot_has_its_own_body_and_same_value_in_any_model525
    {s q f i} (slot : @ExplicitSyntaxSlot525 s q f i) (m : I72.Model) :
    slot.written ∈ f.decl.associated ∧ slot.written.name = q.demand.outputs[i].name ∧
    ∃ ty, evaluateMixedRhs401 (actualNamedMixedRead401 m) slot.rhs = some ty ∧
        evaluateMixedRhs401 (sourceRead401 m (f.slots (.explicit slot.written))) slot.plan = some ty := by
  have original := slot.source
  cases original with
  | explicit _ member name =>
    exact ⟨member,name,GeneralDeclarativeI65.source_and_lexically_instantiated_tree_read_same_model401
      slot.plan slot.rhs slot.formed m⟩

end Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525
