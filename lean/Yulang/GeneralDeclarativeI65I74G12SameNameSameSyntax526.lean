import Yulang.GeneralDeclarativeI65I74G12TapeOrdinals526

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalDefault526

open GeneralDeclarativeI65 (AuthoredBodyFrame393)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralDictionaryAssociatedProvenance (lookup_exact)
open GeneralDeclarativeOutputs320 (bodyPattern)
open GeneralDeclarationPatterns (normalize)
open OriginalExplicit525 (compilePresentB6Plan525 every_original_typed_B6_annotation_compiles_from_its_own_syntax525)

theorem distinct_ordinals_of_the_same_original_name_read_the_same_body_and_typed_rhs526
    {s : GeneralDeclarativeI65.State} {q : I72.Request}
    {f : AuthoredBodyFrame393 s q} (ident : f.decl.Identified)
    {i j : Fin q.demand.outputs.length} (a : AuthoredOutputSlot526 f i) (b : AuthoredOutputSlot526 f j)
    (same : q.demand.outputs[i].name = q.demand.outputs[j].name) :
    a.wire.body = b.wire.body ∧ a.wire.typedRhs = b.wire.typedRhs := by
  obtain ⟨l,lo,lp,lr,le⟩ := a
  obtain ⟨r,ro,rp,rr,re⟩ := b
  have one := (lookup_exact _ _ ident.2.2.1 _ _).mpr lo
  have two := (lookup_exact _ _ ident.2.2.1 _ _).mpr ro
  rw [same] at one
  have matchBody : l = r := Option.some.inj (one.symm.trans two)
  subst r
  have one := every_original_typed_B6_annotation_compiles_from_its_own_syntax525 lp _ (Nat.le_refl _)
  have two := every_original_typed_B6_annotation_compiles_from_its_own_syntax525 rp _ (Nat.le_refl _)
  have lpEq : compilePresentB6Plan525 s false (normalize (bodyPattern l)) = some lp := one
  have rpEq : compilePresentB6Plan525 s false (normalize (bodyPattern l)) = some rp := two
  have hs : lp = rp := Option.some.inj (lpEq.symm.trans rpEq)
  subst rp
  have sameSyntax : lr = rr := Option.some.inj (le.symm.trans re)
  cases sameSyntax
  exact ⟨rfl,rfl⟩

theorem the_output_target_does_not_choose_a_second_syntax_for_a_repeated_name526
    {s : GeneralDeclarativeI65.State} {q : I72.Request}
    {f : AuthoredBodyFrame393 s q} (ident : f.decl.Identified)
    {writes : List Check408.Write} (accepted : ExactAuthoredOutputTape526 f writes)
    (i j : Fin q.demand.outputs.length)
    (same : q.demand.outputs[i].name = q.demand.outputs[j].name) :
    ∃ a b : Check408.Write, writes[i.val]? = some a ∧ writes[j.val]? = some b ∧
      a.body = b.body ∧ a.typedRhs = b.typedRhs ∧
      a.target = q.demand.outputs[i] ∧ b.target = q.demand.outputs[j] ∧
      a.outputOrdinal = i.val ∧ b.outputOrdinal = j.val := by
  obtain ⟨a,p⟩ := each_list_number_is_the_exact_original_wire_of_that_number526 accepted i
  obtain ⟨b,q⟩ := each_list_number_is_the_exact_original_wire_of_that_number526 accepted j
  obtain ⟨body,rhs⟩ :=
    distinct_ordinals_of_the_same_original_name_read_the_same_body_and_typed_rhs526 ident a b same
  exact ⟨a.wire,b.wire,p,q,body,rhs,rfl,rfl,rfl,rfl⟩

end Yulang.GeneralDeclarativeI65.I72.OriginalDefault526
