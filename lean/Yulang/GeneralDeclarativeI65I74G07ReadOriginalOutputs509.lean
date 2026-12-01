import Yulang.GeneralDeclarativeI65I74G07PhysicalCatalogue509

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open RetainedFull445 (FullProblem)
open GeneralDeclarativeI65 (AuthoredBodyFrame393 NamedMixedOutput401 substituteMixedRhs401 instantiateName401
  CandidateTape TapedMatch SelectedHeadOrigin395)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralDeclarations (DeclarationChecked)
open GeneralDictionaryAssociatedProvenance (lookup lookup_exact)

/-- Retake this exact typed output at the real demand's ordinal.
A lookup for a different body or a caller-supplied named RHS is not used. -/
def readOriginalNamedOutput509 {p : FullProblem} {q : I72.Request}
    (f : AuthoredBodyFrame393 p.old.state.core q)
    (checked : DeclarationChecked (authoredRegistry p.old.state.core.current).constructors
      (authoredRegistry p.old.state.core.current).roles f.decl)
    (i : Fin q.demand.outputs.length) : Option (NamedMixedOutput401 p.old.state.b6 f i) :=
  let roles := (authoredRegistry p.old.state.core.current).roles
  let asked := q.demand.outputs[i].name
  if hasBody : (lookup roles f.decl asked).isSome then
    let body := (lookup roles f.decl asked).get hasBody
    if atAtlas : (p.old.state.b6.read q f.ordinal i body).isSome then
      let typed := (p.old.state.b6.read q f.ordinal i body).get atAtlas
      if hasNamed : (substituteMixedRhs401 (instantiateName401 (f.slots body)) typed).isSome then
        let named := (substituteMixedRhs401 (instantiateName401 (f.slots body)) typed).get hasNamed
        some ⟨body,(lookup_exact roles f.decl checked.identified.2.2.1 asked body).mp
          (Option.some_get hasBody).symm,typed,(Option.some_get atAtlas).symm,
          named,(Option.some_get hasNamed).symm⟩
      else none
    else none
  else none

theorem every_actual_output_reads_back_exact_source_atlas_and_capture509
    {p : FullProblem} {q : I72.Request} (f : AuthoredBodyFrame393 p.old.state.core q)
    (checked : DeclarationChecked (authoredRegistry p.old.state.core.current).constructors
      (authoredRegistry p.old.state.core.current).roles f.decl)
    (i : Fin q.demand.outputs.length) (out : NamedMixedOutput401 p.old.state.b6 f i) :
    readOriginalNamedOutput509 f checked i = some out := by
  have body := (lookup_exact _ _ checked.identified.2.2.1 _ _).mpr out.supplied
  cases out with
  | mk b ok typed oldRead named formed =>
    change lookup (authoredRegistry p.old.state.core.current).roles f.decl
      q.demand.outputs[i].name = some b at body
    simp [readOriginalNamedOutput509]
    let originalBody := lookup (authoredRegistry p.old.state.core.current).roles f.decl q.demand.outputs[i].name
    have hbody : originalBody.isSome = true := by rw [show originalBody = some b from body]; rfl
    have sameBody : originalBody.get hbody = b := Option.some.inj ((Option.some_get hbody).trans body)
    refine ⟨hbody,sameBody,?_⟩
    subst b
    let reading := p.old.state.b6.read q f.ordinal i (originalBody.get hbody)
    have hread : reading.isSome = true := by rw [show reading = some typed from oldRead]; rfl
    have samePlan : reading.get hread = typed := Option.some.inj ((Option.some_get hread).trans oldRead)
    refine ⟨hread,heq_of_eq samePlan,?_⟩
    subst typed
    let lexicallyNamed := substituteMixedRhs401 (instantiateName401 (f.slots (originalBody.get hbody))) (reading.get hread)
    have hexact : lexicallyNamed.isSome = true := by rw [show lexicallyNamed = some named from formed]; rfl
    have sameRhs : lexicallyNamed.get hexact = named := Option.some.inj ((Option.some_get hexact).trans formed)
    exact ⟨hexact,heq_of_eq sameRhs⟩

def readAllOriginalOutputs509 {p : FullProblem} {q : I72.Request}
    (f : AuthoredBodyFrame393 p.old.state.core q)
    (checked : DeclarationChecked (authoredRegistry p.old.state.core.current).constructors
      (authoredRegistry p.old.state.core.current).roles f.decl) :
    Option ((i : Fin q.demand.outputs.length) → NamedMixedOutput401 p.old.state.b6 f i) :=
  if every : ∀ i, (readOriginalNamedOutput509 f checked i).isSome = true then
    some (fun i => (readOriginalNamedOutput509 f checked i).get (every i))
  else none

theorem original_ordered_outputs_all_read_back_from_that_frame509
    {p : FullProblem} {q : I72.Request} (f : AuthoredBodyFrame393 p.old.state.core q)
    (checked : DeclarationChecked (authoredRegistry p.old.state.core.current).constructors
      (authoredRegistry p.old.state.core.current).roles f.decl)
    (outputs : (i : Fin q.demand.outputs.length) → NamedMixedOutput401 p.old.state.b6 f i) :
    readAllOriginalOutputs509 f checked = some outputs := by
  have every := fun i => every_actual_output_reads_back_exact_source_atlas_and_capture509 f checked i (outputs i)
  have has : ∀ i, (readOriginalNamedOutput509 f checked i).isSome = true := by
    intro i
    rw [every i]
    rfl
  unfold readAllOriginalOutputs509
  rw [dite_eq_left has]
  apply congrArg some
  funext i
  exact Option.some.inj ((Option.some_get (has i)).trans (every i))

structure OriginalSelectedFrame509 (p : FullProblem) (q : I72.Request) where
  frame : AuthoredBodyFrame393 p.old.state.core q
  tape : CandidateTape p.old.state.core q (GeneralDeclarativeI65.visible p.old.state.core q)
  picked : TapedMatch p.old.state.core q tape frame.decl
  origin : SelectedHeadOrigin395 (row := frame.decl) tape
  ordinal : origin.rawOrdinal = frame.ordinal
  checked : DeclarationChecked (authoredRegistry p.old.state.core.current).constructors
    (authoredRegistry p.old.state.core.current).roles frame.decl
  captures :
    match origin.pick.head with
    | .ordered before _ =>
      ∀ n ∈ frame.decl.inputNames, (frame.names.input n).center = (before n).center
    | .joined read => ∀ n ∈ frame.decl.inputNames, (frame.names.input n).center = read.actualValue

def makeOriginalEventCell509 {p : FullProblem} {q : I72.Request}
    (f : OriginalSelectedFrame509 p q)
    (outputs : (i : Fin q.demand.outputs.length) → NamedMixedOutput401 p.old.state.b6 f.frame i) :
    ActualEventCell509 p q :=
  let event : Event p.old.state q := ⟨f.frame,f.origin.pick.head,outputs⟩
  have matched : CapturesActualHead event := by
    unfold CapturesActualHead
    dsimp only [event]
    cases h : f.origin.pick.head <;> simpa only [h] using f.captures
  ⟨event,⟨f.tape,f.picked,f.origin,f.ordinal,rfl,⟨f.checked,matched⟩,f.picked.clearRoot⟩⟩

def realizeCheckedSelectedFrame509 {p : FullProblem} {q : I72.Request}
    (f : OriginalSelectedFrame509 p q) : Option (ActualEventCell509 p q) :=
  (readAllOriginalOutputs509 f.frame f.checked).map (makeOriginalEventCell509 f)

theorem the_actual_frame_outputs_create_its_exact_original_catalogue_cell509
    {p : FullProblem} {q : I72.Request} (f : OriginalSelectedFrame509 p q)
    (outputs : (i : Fin q.demand.outputs.length) → NamedMixedOutput401 p.old.state.b6 f.frame i) :
    realizeCheckedSelectedFrame509 f = some (makeOriginalEventCell509 f outputs) := by
  simp [realizeCheckedSelectedFrame509,original_ordered_outputs_all_read_back_from_that_frame509 f.frame f.checked outputs]

theorem a_realized_catalogue_cell_has_only_its_original_frame_head_and_where_children509
    {p : FullProblem} {q : I72.Request} (f : OriginalSelectedFrame509 p q)
    (cell : ActualEventCell509 p q) (ok : realizeCheckedSelectedFrame509 f = some cell) :
    cell.1.frame = f.frame ∧ cell.1.kids = GeneralDeclarativeI65.frameWhereKids400 f.frame := by
  obtain ⟨_,_,encoded⟩ := Option.map_eq_some_iff.mp ok
  subst cell
  exact ⟨rfl,rfl⟩

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
