import Yulang.GeneralDeclarativeI65I74G11SyntaxReflection525

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525

open GeneralDeclarativeI65 (AuthoredBodyFrame393 B6OccurrenceAtlas401 NamedMixedOutput401 B6MixedRhs401)
open GeneralDeclarationPatterns (Pattern normalize)
open GeneralDictionaryAssociatedProvenance (Body)
open GeneralDeclarativeOutputs320 (bodyPattern)
open ResidualScope508 (decodeRowWrite509)
open RetainedFull445 (FullProblem)

theorem no_other_typed_plan_can_replace_the_computed_original_syntax_plan525
    {s : GeneralDeclarativeI65.State} {c : Bool} {pat : Pattern} (left right : B6MixedRhs401 s c pat) :
    left = right := by
  have a := every_original_typed_B6_annotation_compiles_from_its_own_syntax525 left
    (2 * sourceSize525 pat + 1) (Nat.le_refl _)
  have b := every_original_typed_B6_annotation_compiles_from_its_own_syntax525 right
    (2 * sourceSize525 pat + 1) (Nat.le_refl _)
  exact Option.some.inj (a.symm.trans b)

def enrichAtlas525 {s : GeneralDeclarativeI65.State}
    (old new : B6OccurrenceAtlas401 s) : B6OccurrenceAtlas401 s :=
  ⟨fun q ord i body => (old.read q ord i body).orElse (fun _ => new.read q ord i body)⟩

theorem enrich_atlas_preserves_every_old_exact_entry525
    {s : GeneralDeclarativeI65.State} (old new : B6OccurrenceAtlas401 s) {q ord i body} {plan}
    (h : old.read q ord i body = some plan) :
    (enrichAtlas525 old new).read q ord i body = some plan := by
  simp [enrichAtlas525,h]

theorem enrich_atlas_cannot_shadow_an_independently_computed_typed_plan_with_a_different_plan525
    {s : GeneralDeclarativeI65.State} (old new : B6OccurrenceAtlas401 s) {q ord i body} {plan}
    (h : new.read q ord i body = some plan) :
    (enrichAtlas525 old new).read q ord i body = some plan := by
  cases prev : old.read q ord i body with
  | none => simp [enrichAtlas525,prev,h]
  | some other =>
    have same := no_other_typed_plan_can_replace_the_computed_original_syntax_plan525 other plan
    simpa [same] using enrich_atlas_preserves_every_old_exact_entry525 old new prev

def liftOutputIntoAtlas525 {s : GeneralDeclarativeI65.State} {q : I72.Request}
    {old new : B6OccurrenceAtlas401 s} {f : AuthoredBodyFrame393 s q} {i}
    (out : NamedMixedOutput401 old f i)
    (agrees : new.read q f.ordinal i out.body = some out.plan) : NamedMixedOutput401 new f i :=
  ⟨out.body,out.supplied,out.plan,agrees,out.rhs,out.formed⟩

def embedRetainedBeforeEnrichment525 {s : I72.State}
    (new : B6OccurrenceAtlas401 s.core) (r : RetainedEquation s) :
    RetainedEquation (⟨s.core,enrichAtlas525 s.b6 new⟩ : I72.State) :=
  ⟨r.request,r.frame,r.outputOrdinal,liftOutputIntoAtlas525 r.output
    (enrich_atlas_preserves_every_old_exact_entry525 s.b6 new r.output.originalTyped)⟩

theorem old_row_survives_atlas_enrichment_at_its_exact_address_and_means_the_same_equality525
    {s : I72.State} (new : B6OccurrenceAtlas401 s.core) (r : RetainedEquation s) (m : I72.Model) :
    decodeRowWrite509 (embedRetainedBeforeEnrichment525 new r) = decodeRowWrite509 r ∧
      ((embedRetainedBeforeEnrichment525 new r).Means m ↔ r.Means m) :=
  ⟨rfl,Iff.rfl⟩

def enrichFullProblem525 (p : FullProblem) (new : B6OccurrenceAtlas401 p.old.state.core) : FullProblem :=
  ⟨⟨⟨p.state.base.core,enrichAtlas525 p.state.base.b6 new⟩,
    p.state.retained.map (embedRetainedBeforeEnrichment525 new)⟩,p.root⟩

theorem making_typed_output_annotations_available_does_not_change_any_fitting_model525
    (p : FullProblem) (new : B6OccurrenceAtlas401 p.old.state.core) (m : I72.Model) :
    FitsFull (enrichFullProblem525 p new).state m ↔ FitsFull p.state m := by
  constructor
  · rintro ⟨same,retained⟩
    exact ⟨same,fun r h => retained (embedRetainedBeforeEnrichment525 new r) (List.mem_map_of_mem h)⟩
  · rintro ⟨same,retained⟩
    refine ⟨same,?_⟩
    intro row h
    obtain ⟨r,belongs,rfl⟩ := List.mem_map.mp h
    exact retained r belongs

end Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525
