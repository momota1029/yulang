import Yulang.GeneralDeclarativeI65I74G12Goal526

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalDefault526

open GeneralDeclarativeI65 (AuthoredBodyFrame393 B6OccurrenceAtlas401 NamedMixedOutput401)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralDeclarativeOutputs320 (bodyPattern)
open GeneralDeclarationPatterns (normalize)
open GeneralDictionaryAssociatedProvenance (Body lookup lookup_exact)
open RetainedFull445 (FullProblem liftProblem)
open ResidualScope508 (requestEq509 decodeRowWrite509)
open OriginalExplicit525 (compilePresentB6Plan525 every_original_typed_B6_annotation_compiles_from_its_own_syntax525)
open WholeMerge517 (readAllOriginalOutputs518 all_named_outputs_read_back_from_their_real_frame518)

/-- Both body forms keep the original source lookup; the default is not
a second candidate if a same-name explicit definition is found. -/
def sourceOutputAtlas526 {s : GeneralDeclarativeI65.State} {root : I72.Request}
    (f : AuthoredBodyFrame393 s root) : B6OccurrenceAtlas401 s :=
  ⟨fun q ord i body =>
    letI := requestEq509
    if q = root ∧ ord = f.ordinal ∧
        lookup (authoredRegistry s.current).roles f.decl q.demand.outputs[i].name = some body then
      compilePresentB6Plan525 s false (normalize (bodyPattern body))
    else none⟩

theorem original_slot_plan_replays_only_at_its_authored_address526
    {s : GeneralDeclarativeI65.State} {q : I72.Request} {f : AuthoredBodyFrame393 s q}
    (ident : f.decl.Identified) (i : Fin q.demand.outputs.length) (a : AuthoredOutputSlot526 f i) :
    (sourceOutputAtlas526 f).read q f.ordinal i a.body = some a.plan := by
  have own := (lookup_exact _ _ ident.2.2.1 _ _).mpr a.origin
  have plan := every_original_typed_B6_annotation_compiles_from_its_own_syntax525 a.plan _ (Nat.le_refl _)
  change compilePresentB6Plan525 s false (normalize (bodyPattern a.body)) = some a.plan at plan
  letI := requestEq509
  change (if q = q ∧ f.ordinal = f.ordinal ∧
    lookup (authoredRegistry s.current).roles f.decl q.demand.outputs[i].name = some a.body
    then compilePresentB6Plan525 s false (normalize (bodyPattern a.body)) else none) = some a.plan
  rw [ite_eq_left ⟨rfl,rfl,own⟩]
  exact plan

theorem compiled_atlas_refuses_another_request_raw_declaration_or_wrong_body526
    {s : GeneralDeclarativeI65.State} {root q : I72.Request} (f : AuthoredBodyFrame393 s root)
    (ord : Nat) (i : Fin q.demand.outputs.length) (body : Body)
    (wrong : q ≠ root ∨ ord ≠ f.ordinal ∨
      lookup (authoredRegistry s.current).roles f.decl q.demand.outputs[i].name ≠ some body) :
    (sourceOutputAtlas526 f).read q ord i body = none := by
  letI := requestEq509
  change (if q = root ∧ ord = f.ordinal ∧
    lookup (authoredRegistry s.current).roles f.decl q.demand.outputs[i].name = some body
    then compilePresentB6Plan525 s false (normalize (bodyPattern body)) else none) = none
  exact ite_eq_right (fun h => wrong.elim (fun bad => bad h.1)
    (fun rest => rest.elim (fun bad => bad h.2.1) (fun bad => bad h.2.2)))

def atlasOutput526 {s : GeneralDeclarativeI65.State} {q : I72.Request} {f : AuthoredBodyFrame393 s q}
    (ident : f.decl.Identified) (i : Fin q.demand.outputs.length) (a : AuthoredOutputSlot526 f i) :
    NamedMixedOutput401 (sourceOutputAtlas526 f) f i :=
  ⟨a.body,a.origin,a.plan,original_slot_plan_replays_only_at_its_authored_address526 ident i a,a.rhs,a.formed⟩

def authoredOutputProblem526 {s : GeneralDeclarativeI65.State} {q : I72.Request}
    (f : AuthoredBodyFrame393 s q) : FullProblem :=
  liftProblem ⟨⟨s,sourceOutputAtlas526 f⟩,q⟩

def produceAuthoredOutputs526 {s : GeneralDeclarativeI65.State} {q : I72.Request}
    (f : AuthoredBodyFrame393 s q) (ident : f.decl.Identified) : Option (List Check408.Write) :=
  (readAllOriginalOutputs518 (s := (authoredOutputProblem526 f).old.state) f ident).map fun outputs =>
    List.ofFn (fun i => (⟨(outputs i).body,(outputs i).supplied,(outputs i).plan,
      (outputs i).rhs,(outputs i).formed⟩ : AuthoredOutputSlot526 f i).wire)

theorem output_tape_compiler_reflects_every_original_body_at_its_original_order526
    {s : GeneralDeclarativeI65.State} {q : I72.Request}
    (f : AuthoredBodyFrame393 s q) (ident : f.decl.Identified) (writes : List Check408.Write) :
    produceAuthoredOutputs526 f ident = some writes ↔ ExactAuthoredOutputTape526 f writes := by
  constructor
  · intro h
    obtain ⟨out,_,same⟩ := Option.map_eq_some_iff.mp h
    exact ⟨fun i => ⟨(out i).body,(out i).supplied,(out i).plan,(out i).rhs,(out i).formed⟩,same.symm⟩
  · rintro ⟨slots,rfl⟩
    have read := all_named_outputs_read_back_from_their_real_frame518
      (s := (authoredOutputProblem526 f).old.state) f ident (fun i => atlasOutput526 ident i (slots i))
    unfold produceAuthoredOutputs526
    rw [read]
    rfl

def checkAuthoredOutputs526 {s : GeneralDeclarativeI65.State} {q : I72.Request}
    (f : AuthoredBodyFrame393 s q) (ident : f.decl.Identified) (writes : List Check408.Write) : Bool :=
  ((produceAuthoredOutputs526 f ident).map (WhereAssociated432.compareWrites432 writes)).getD false

theorem output_tape_checker_does_not_replace_a_body_name_target_or_output_position526
    {s : GeneralDeclarativeI65.State} {q : I72.Request}
    (f : AuthoredBodyFrame393 s q) (ident : f.decl.Identified) (writes : List Check408.Write) :
    checkAuthoredOutputs526 f ident writes = true ↔ ExactAuthoredOutputTape526 f writes := by
  rw [←output_tape_compiler_reflects_every_original_body_at_its_original_order526 f ident]
  cases h : produceAuthoredOutputs526 f ident with
  | none => simp [checkAuthoredOutputs526,h]
  | some out =>
    simp only [checkAuthoredOutputs526,h,Option.map_some,Option.getD_some,
      WhereAssociated432.compare_writes_exact432,Option.some.injEq]
    exact ⟨Eq.symm,Eq.symm⟩

end Yulang.GeneralDeclarativeI65.I72.OriginalDefault526
