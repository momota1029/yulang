import Yulang.GeneralDeclarativeI65I74G11CompilePlanExact525

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525

open GeneralDeclarativeI65 (AuthoredBodyFrame393 B6OccurrenceAtlas401 B6MixedRhs401 NamedMixedOutput401)
open GeneralDeclarationPatterns (normalize)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralDeclarativeOutputs320 (bodyPattern)
open GeneralDictionaryAssociatedProvenance (Body Supplies lookup lookup_exact)
open RetainedFull445 (FullProblem liftProblem)
open ResidualScope508 (requestEq509 decodeRowWrite509)

/-- Compute, rather than accept, the typed annotation for one exact
original explicit body. A request or authored ordinal change does not
let the same annotation authorize another source address. -/
def sourceExplicitAtlas525 {s : GeneralDeclarativeI65.State} {root : I72.Request}
    (f : AuthoredBodyFrame393 s root) : B6OccurrenceAtlas401 s :=
  ⟨fun q ord i body =>
    letI := requestEq509
    if q = root ∧ ord = f.ordinal then
      if isExplicit525 body &&
          decide (lookup (authoredRegistry s.current).roles f.decl q.demand.outputs[i].name = some body) then
        compilePresentB6Plan525 s false (normalize (bodyPattern body))
      else none
    else none⟩

theorem source_atlas_never_overwrites_another_request_or_authored_ordinal525
    {s : GeneralDeclarativeI65.State} {q root : I72.Request} (f : AuthoredBodyFrame393 s root)
    (ord : Nat) (i : Fin q.demand.outputs.length) (body : Body) (apart : q ≠ root ∨ ord ≠ f.ordinal) :
    (sourceExplicitAtlas525 f).read q ord i body = none := by
  rcases apart with h|h <;> simp [sourceExplicitAtlas525,h]

theorem a_typed_explicit_plan_replays_at_the_same_compiled_source_atlas_slot525
    {s : GeneralDeclarativeI65.State} {q : I72.Request}
    (f : AuthoredBodyFrame393 s q) (ident : f.decl.Identified)
    (i : Fin q.demand.outputs.length) (eq : GeneralDeclarations.Equation)
    (source : Supplies (authoredRegistry s.current).roles f.decl q.demand.outputs[i].name (.explicit eq))
    (plan : B6MixedRhs401 s false (normalize (bodyPattern (.explicit eq)))) :
    (sourceExplicitAtlas525 f).read q f.ordinal i (.explicit eq) = some plan := by
  have lookupBody := (lookup_exact _ _ ident.2.2.1 _ _).mpr source
  have same := every_original_typed_B6_annotation_compiles_from_its_own_syntax525 plan _ (Nat.le_refl _)
  simpa [sourceExplicitAtlas525,isExplicit525,compilePresentB6Plan525] using (And.intro lookupBody same)

def sourceExplicitProblem525 {s : GeneralDeclarativeI65.State} {q : I72.Request}
    (f : AuthoredBodyFrame393 s q) : FullProblem :=
  liftProblem ⟨⟨s,sourceExplicitAtlas525 f⟩,q⟩

def produceExplicitWritesFromSyntax525 {s : GeneralDeclarativeI65.State} {q : I72.Request}
    (f : AuthoredBodyFrame393 s q) (ident : f.decl.Identified) : Option (List Check408.Write) :=
  (produceExplicitRows525 (p := sourceExplicitProblem525 f) f ident).map (List.map decodeRowWrite509)

def readbackInComputedAtlas525 {s : GeneralDeclarativeI65.State} {q : I72.Request}
    {atlas : B6OccurrenceAtlas401 s} (f : AuthoredBodyFrame393 s q) (ident : f.decl.Identified)
    (i : Fin q.demand.outputs.length) (old : NamedMixedOutput401 atlas f i)
    (explicit : isExplicit525 old.body = true) :
    NamedMixedOutput401 (sourceExplicitAtlas525 f) f i :=
  ⟨old.body,old.supplied,old.plan,by
    obtain ⟨eq,same⟩ := (explicit_body_test_iff_original_equation525 _).mp explicit
    cases old with
    | mk body supplied plan original tree formed =>
      change body = .explicit eq at same
      subst body
      exact a_typed_explicit_plan_replays_at_the_same_compiled_source_atlas_slot525 f ident i eq supplied plan,
    old.rhs,old.formed⟩

theorem previous_explicit_atlas_cannot_supply_a_different_encoding_or_change_any_target525
    {p : FullProblem} (f : AuthoredBodyFrame393 p.old.state.core p.old.root)
    (ident : f.decl.Identified) {rows : List (RetainedEquation p.old.state)}
    (h : ExactExplicitRows525 f rows) :
    produceExplicitWritesFromSyntax525 f ident = some (rows.map decodeRowWrite509) := by
  obtain ⟨out,explicit,rfl⟩ := h
  let rebuilt (i : Fin p.old.root.demand.outputs.length) :=
    readbackInComputedAtlas525 f ident i (out i) ((explicit_body_test_iff_original_equation525 _).mpr (explicit i))
  have has : ExactExplicitRows525 (p := sourceExplicitProblem525 f) f
      (List.ofFn fun i => ⟨p.old.root,f,i,rebuilt i⟩) := ⟨rebuilt,explicit,rfl⟩
  have run := (explicit_producer_has_every_original_slot_once_and_only_in_its_actual_order525
    (p := sourceExplicitProblem525 f) f ident _).mpr has
  unfold produceExplicitWritesFromSyntax525
  rw [run]
  simp only [Option.map_some,List.map_ofFn]
  rfl

end Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525
