import Yulang.GeneralDeclarativeI65I74G08FinitePlain521
import Yulang.GeneralDeclarativeI65I74G08FixedMeanings521

set_option maxHeartbeats 30000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open GeneralDeclarativeI65 (AuthoredBodyFrame393)
open CandidateTape485
open PlainMerged416 (variantRow416)

open GeneralDeclarationPatterns (Pattern variablesArgs)

theorem the_raw_plain_binders_are_exactly_the_variables_in_their_written_tag_group521
    (tag : Nat) (t : PlainTagTree517) :
    (authoredPlainTagTree517 tag t).variables = t.binders := by
  induction t with
  | binder => rfl
  | merge a b ihA ihB =>
    simp [authoredPlainTagTree517,PlainTagTree517.binders,Pattern.variables,ihA,ihB]

private theorem authored_pattern_variable_in_its_full_raw_head521
    {d : List Pattern} {pat : Pattern} {x : Nat} (member : pat ∈ d) (used : x ∈ pat.variables) :
    x ∈ variablesArgs d := by
  induction d with
  | nil => cases member
  | cons h tail ih =>
    rcases List.mem_cons.mp member with rfl|less
    · exact List.mem_append_left _ used
    · exact List.mem_append_right _ (ih less)

def priorAttachedPlainSource521 {p : FullProblem} (s : SourceLedger502 p)
    {f : AuthoredBodyFrame393 p.old.state.core p.old.root} {r : LocalPlainWholeReport517} {w : LocalPlainWholeWitness517}
    (a : PlainLocalAtFrame518 (s:=p.old.state) f (PlainSourceRows518 s) r w) (visible : Nat)
    (cell : OriginalRosterCell485 p visible (f.ordinal,f.decl)) :
    G08PlainSource521 p s ⟨visible,r⟩ := by
  let observation := a.read.place
  have whereAt : OriginalRosterCell485 p visible (r.declaration,a.read.declared) := by
    rw [a.ordinal,a.declared]
    exact cell
  exact ⟨a.read.declared,whereAt,a.read.tree,a.read.actualGroup,a.read.merged,observation.arg,observation.atArgument,
    observation.payload,observation.source,List.mem_of_getElem? observation.atOrigin,observation.centerOfArgument,
    observation.originEndpoint,a.issuer,(s.visible _).mp (a.backed _ List.mem_cons_self),
    List.mem_of_getElem? observation.centerRow,
    (s.visible _).mp (a.backed _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))),
    a.read.literalCaptures,a.read.safe⟩

theorem each_C518_plain_packet_already_discharge_its_frozen_G08_source_and_exact_body_attachment521
    {p : FullProblem} (s : SourceLedger502 p)
    {f : AuthoredBodyFrame393 p.old.state.core p.old.root} {r : LocalPlainWholeReport517} {w : LocalPlainWholeWitness517}
    (a : PlainLocalAtFrame518 (s:=p.old.state) f (PlainSourceRows518 s) r w) (visible : Nat)
    (cell : OriginalRosterCell485 p visible (f.ordinal,f.decl)) (safeOutputs : f.decl.OutputOnly) :
    G08PlainAttached521 (priorAttachedPlainSource521 s a visible cell) f ∧
    ∃ wire, checkFinitePlain521 p s ⟨visible,r⟩ wire = true := by
  constructor
  · change f.ordinal = r.declaration ∧ f.decl = a.read.declared ∧
      ∀ x ∈ a.read.tree.binders, f.input x = a.read.place.payload
    refine ⟨a.ordinal.symm,a.declared.symm,?_⟩
    intro binder inTree
    have actual := a.read.actualGroup
    change a.read.declared.head[r.argument]? = some (authoredPlainTagTree517 r.tag a.read.tree) at actual
    rw [a.declared] at actual
    have noOutput : binder ∉ f.decl.outputNames := by
      intro output
      apply safeOutputs.1 _ output
      apply authored_pattern_variable_in_its_full_raw_head521 (List.mem_of_getElem? actual)
      rwa [the_raw_plain_binders_are_exactly_the_variables_in_their_written_tag_group521]
    simpa [GeneralDeclarativeI65.AuthoredBodyFrame393.names,GeneralDeclarativeFrameReadback325.sourceNames,
      GeneralDeclarativeProducedNames325.table,noOutput] using a.sameInput binder inTree
  · exact (the_finite_plain_clause_is_exact_for_the_fixed_independent_source_without_a_join_row521 ..).mpr
      ⟨priorAttachedPlainSource521 s a visible cell⟩

theorem every_actual_argument_in_a_C518_attached_tape_maps_to_a_fixed_local_source521
    {p : FullProblem} (s : SourceLedger502 p)
    {f : AuthoredBodyFrame393 p.old.state.core p.old.root} {i packets}
    (t : OriginalPlainArgumentTape518 (s:=p.old.state) f (PlainSourceRows518 s) i packets)
    (vis : Nat) (cell : OriginalRosterCell485 p vis (f.ordinal,f.decl)) (out : f.decl.OutputOnly) (j : Nat) (inside : j < packets.length) :
    ∃ report : LocalPlainWholeReport517,
      report.argument = i+j ∧
      ∃ a : G08PlainSource521 p s ⟨vis,report⟩, G08PlainAttached521 a f := by
  induction t generalizing j with
  | nil => simp at inside
  | @cons start r wire tail same packet rest ih =>
    cases j with
    | zero =>
      exact ⟨r,by simpa using same,priorAttachedPlainSource521 s packet vis cell,
        (each_C518_plain_packet_already_discharge_its_frozen_G08_source_and_exact_body_attachment521 s packet vis cell out).1⟩
    | succ k =>
      obtain ⟨report,position,a,body⟩ := ih k (by simpa using inside)
      exact ⟨report,by rw [position]; omega,a,body⟩

/-- One common interface for the proof-bearing positive results of
C518 (all-plain), C519 (signed open), and C520 (guarded mixed).
The election/authority hypotheses remain with those entries. -/
theorem whichever_existing_election_read_the_plain_body_every_actual_argument_is_in_the_fixed_goal_scope521
    {p : FullProblem} (s : SourceLedger502 p) (winner : SelectedG08Cell518 p (PlainSourceRows518 s))
    (a : PlainCandidateAtOriginalSlot518 p (PlainSourceRows518 s) winner.raw winner.decl)
    (b : LiteralG08Body518 p.old.state p.old.root) (body : b.frame = a.frame) :
    ∀ i : Fin p.old.root.demand.arguments.length,
      ∃ r : LocalPlainWholeReport517,
        r.argument = i.val ∧
        ∃ j : G08PlainSource521 p s ⟨winner.visible,r⟩, G08PlainAttached521 j b.frame := by
  intro i
  have seat : OriginalRosterCell485 p winner.visible (a.frame.ordinal,a.frame.decl) := by
    rw [a.exactOrdinal,a.exactDecl]
    exact winner.actual
  have belongs : i.val < a.packets.length := by rw [a.completeHead.argumentCount]; exact i.isLt
  obtain ⟨r,atArg,j,attached⟩ := every_actual_argument_in_a_C518_attached_tape_maps_to_a_fixed_local_source521
    s a.completeHead.supplied winner.visible seat a.ready.outputOnly i.val belongs
  exact ⟨r,by simpa using atArg,j,body.symm ▸ attached⟩

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
