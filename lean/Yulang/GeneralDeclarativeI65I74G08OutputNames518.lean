import Yulang.GeneralDeclarativeI65I74G07ReadOriginalOutputs509

set_option maxHeartbeats 19000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517
open GeneralDeclarativeI65 (AuthoredBodyFrame393 NamedMixedOutput401 substituteMixedRhs401 instantiateName401)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralDeclarations (DeclarationChecked)
open GeneralDictionaryAssociatedProvenance (lookup lookup_exact)
open RetainedFull445 (FullProblem)

/-! Output readback uses only the original unique names, not the old
CountCovered assumption for discharging where clauses. The latter is
not relaxed by this lexical reader. -/
/-- Retake this exact typed output at the real demand's ordinal.
A lookup for a different body or a caller-supplied named RHS is not used. -/
def readOriginalNamedOutput518 {s : I72.State} {q : I72.Request}
    (f : AuthoredBodyFrame393 s.core q)
    (identified : f.decl.Identified)
    (i : Fin q.demand.outputs.length) : Option (NamedMixedOutput401 s.b6 f i) :=
  let roles := (authoredRegistry s.core.current).roles
  let asked := q.demand.outputs[i].name
  if hasBody : (lookup roles f.decl asked).isSome then
    let body := (lookup roles f.decl asked).get hasBody
    if atAtlas : (s.b6.read q f.ordinal i body).isSome then
      let typed := (s.b6.read q f.ordinal i body).get atAtlas
      if hasNamed : (substituteMixedRhs401 (instantiateName401 (f.slots body)) typed).isSome then
        let named := (substituteMixedRhs401 (instantiateName401 (f.slots body)) typed).get hasNamed
        some ⟨body,(lookup_exact roles f.decl identified.2.2.1 asked body).mp
          (Option.some_get hasBody).symm,typed,(Option.some_get atAtlas).symm,
          named,(Option.some_get hasNamed).symm⟩
      else none
    else none
  else none

theorem every_named_output_reads_back_exact_lexical_atlas518
    {s : I72.State} {q : I72.Request} (f : AuthoredBodyFrame393 s.core q)
    (identified : f.decl.Identified)
    (i : Fin q.demand.outputs.length) (out : NamedMixedOutput401 s.b6 f i) :
    readOriginalNamedOutput518 f identified i = some out := by
  have body := (lookup_exact _ _ identified.2.2.1 _ _).mpr out.supplied
  cases out with
  | mk b ok typed oldRead named formed =>
    change lookup (authoredRegistry s.core.current).roles f.decl
      q.demand.outputs[i].name = some b at body
    simp [readOriginalNamedOutput518]
    let originalBody := lookup (authoredRegistry s.core.current).roles f.decl q.demand.outputs[i].name
    have hbody : originalBody.isSome = true := by rw [show originalBody = some b from body]; rfl
    have sameBody : originalBody.get hbody = b := Option.some.inj ((Option.some_get hbody).trans body)
    refine ⟨hbody,sameBody,?_⟩
    subst b
    let reading := s.b6.read q f.ordinal i (originalBody.get hbody)
    have hread : reading.isSome = true := by rw [show reading = some typed from oldRead]; rfl
    have samePlan : reading.get hread = typed := Option.some.inj ((Option.some_get hread).trans oldRead)
    refine ⟨hread,heq_of_eq samePlan,?_⟩
    subst typed
    let lexicallyNamed := substituteMixedRhs401 (instantiateName401 (f.slots (originalBody.get hbody))) (reading.get hread)
    have hexact : lexicallyNamed.isSome = true := by rw [show lexicallyNamed = some named from formed]; rfl
    have sameRhs : lexicallyNamed.get hexact = named := Option.some.inj ((Option.some_get hexact).trans formed)
    exact ⟨hexact,heq_of_eq sameRhs⟩

def readAllOriginalOutputs518 {s : I72.State} {q : I72.Request}
    (f : AuthoredBodyFrame393 s.core q)
    (identified : f.decl.Identified) :
    Option ((i : Fin q.demand.outputs.length) → NamedMixedOutput401 s.b6 f i) :=
  if every : ∀ i, (readOriginalNamedOutput518 f identified i).isSome = true then
    some (fun i => (readOriginalNamedOutput518 f identified i).get (every i))
  else none

theorem all_named_outputs_read_back_from_their_real_frame518
    {s : I72.State} {q : I72.Request} (f : AuthoredBodyFrame393 s.core q)
    (identified : f.decl.Identified)
    (outputs : (i : Fin q.demand.outputs.length) → NamedMixedOutput401 s.b6 f i) :
    readAllOriginalOutputs518 f identified = some outputs := by
  have every := fun i => every_named_output_reads_back_exact_lexical_atlas518 f identified i (outputs i)
  have has : ∀ i, (readOriginalNamedOutput518 f identified i).isSome = true := by
    intro i
    rw [every i]
    rfl
  unfold readAllOriginalOutputs518
  rw [dite_eq_left has]
  apply congrArg some
  funext i
  exact Option.some.inj ((Option.some_get (has i)).trans (every i))


theorem lexical_output_read_is_definitionally_the_old_read_when_legacy_checks_hold518
    {p : FullProblem} {q : I72.Request} (f : AuthoredBodyFrame393 p.old.state.core q)
    (checked : DeclarationChecked (authoredRegistry p.old.state.core.current).constructors
      (authoredRegistry p.old.state.core.current).roles f.decl) :
    readAllOriginalOutputs518 (s:=p.old.state) f checked.identified =
      ResidualScope508.readAllOriginalOutputs509 f checked := rfl

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
