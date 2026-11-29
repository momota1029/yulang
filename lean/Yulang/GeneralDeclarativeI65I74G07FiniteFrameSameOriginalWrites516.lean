import Yulang.GeneralDeclarativeI65I74G07CheckedFrameFootprint516

set_option maxHeartbeats 17000000
namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open GeneralDeclarativeI65 (AuthoredBodyFrame393 NamedMixedOutput401 NamedMixedTree401 B6MixedRhs401
  substituteMixedRhs401 instantiateName401)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarations (DeclarationChecked)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open RetainedFull445 (FullProblem)

theorem restored_frame_inputs_agree_at_each_authored_head_binder516
    {s q} (f : AuthoredBodyFrame393 s q) (h : DeclarationChecked c roles f.decl)
    (n : Nat) (used : n ∈ f.decl.inputNames) :
    (restoreFiniteOriginalFrame516 f).names.input n = f.names.input n :=
  reading_variable_slots_uses_only_input_names_and_actual_produced_outputs516
    (decoding_finite_where_rows_keeps_every_original_position_and_id516 f)
    h _ _ (decoding_finite_captures_keeps_all_original_input_binders516 f) n (.inl used)

def retieNamedRhsToIdenticalSlots516 {s active pat} {old new : Nat → Option Capture}
    (same : old = new) (plan : B6MixedRhs401 s active pat)
    (written : NamedMixedTree401 s old active pat)
    (eq : substituteMixedRhs401 (instantiateName401 old) plan = some written) :
    { r : NamedMixedTree401 s new active pat //
      substituteMixedRhs401 (instantiateName401 new) plan = some r } := by
  cases same
  exact ⟨written,eq⟩

theorem retie_to_the_same_slots_does_not_change_any_encoded_rhs516
    {s active pat} {old new : Nat → Option Capture}
    (same : old = new) (plan : B6MixedRhs401 s active pat)
    (written : NamedMixedTree401 s old active pat)
    (eq : substituteMixedRhs401 (instantiateName401 old) plan = some written) :
    Check408.encodeRhs (retieNamedRhsToIdenticalSlots516 same plan written eq).val =
      Check408.encodeRhs written := by
  cases same; rfl

def retieExactOutputToFiniteFrame516 {s q atlas}
    (f : AuthoredBodyFrame393 s q) (h : DeclarationChecked c roles f.decl)
    (i : Fin q.demand.outputs.length) (o : NamedMixedOutput401 atlas f i) :
    NamedMixedOutput401 atlas (restoreFiniteOriginalFrame516 f) i :=
  let slots := (restored_original_frame_keeps_every_lexical_slot_for_every_output_body516 f h o.body).symm
  let new := retieNamedRhsToIdenticalSlots516 slots o.plan o.rhs o.formed
  ⟨o.body,o.supplied,o.plan,o.originalTyped,new.val,new.property⟩

theorem finite_frame_preserves_the_authored_output_body_and_literal_wire516
    {s q atlas} (f : AuthoredBodyFrame393 s q) (h : DeclarationChecked c roles f.decl)
    (i : Fin q.demand.outputs.length) (o : NamedMixedOutput401 atlas f i) :
    (retieExactOutputToFiniteFrame516 f h i o).body = o.body ∧
    Check408.encodeRhs (retieExactOutputToFiniteFrame516 f h i o).rhs = Check408.encodeRhs o.rhs :=
  ⟨rfl,retie_to_the_same_slots_does_not_change_any_encoded_rhs516 _ _ _ _⟩

def restoreOriginalEventWithFiniteFrame516 {p : FullProblem} {q : I72.Request}
    (e : Event p.old.state q) (h : GeneralNode e) : Event p.old.state q :=
  ⟨restoreFiniteOriginalFrame516 e.frame,e.head,
    fun i => retieExactOutputToFiniteFrame516 e.frame h.checked i (e.outputs i)⟩

theorem finite_original_event_preserves_the_entire_written_child_request_list516
    {p : FullProblem} {q : I72.Request} (e : Event p.old.state q) (h : GeneralNode e) :
    (restoreOriginalEventWithFiniteFrame516 e h).kids = e.kids :=
  restored_original_frame_keeps_every_where_occurrence_and_its_entire_demand516 e.frame h.checked

theorem finite_original_event_preserves_every_literal_output_row_and_its_order516
    {p : FullProblem} {q : I72.Request} (e : Event p.old.state q) (h : GeneralNode e) :
    Check408.encodedEventWrites (restoreOriginalEventWithFiniteFrame516 e h) =
      Check408.encodedEventWrites e := by
  unfold Check408.encodedEventWrites
  apply congrArg List.ofFn
  funext i
  let o := e.outputs i
  have sameRhs := (finite_frame_preserves_the_authored_output_body_and_literal_wire516 e.frame h.checked i o).2
  change Check408.Write.mk q.occurrence e.frame.ordinal i.val q.demand.outputs[i]
    o.body
    (Check408.encodeRhs (retieExactOutputToFiniteFrame516 e.frame h.checked i o).rhs) =
    Check408.Write.mk q.occurrence e.frame.ordinal i.val q.demand.outputs[i] o.body (Check408.encodeRhs o.rhs)
  rw [sameRhs]

theorem finite_frame_keeps_actual_captures_of_the_same_selected_head516
    {p : FullProblem} {q : I72.Request} (e : Event p.old.state q) (h : GeneralNode e) :
    CapturesActualHead (restoreOriginalEventWithFiniteFrame516 e h) := by
  have prior := h.captures
  unfold CapturesActualHead at prior ⊢
  dsimp only [restoreOriginalEventWithFiniteFrame516] at *
  cases hh : e.head
  · simp only [hh] at prior
    intro n used
    rw [restored_frame_inputs_agree_at_each_authored_head_binder516 e.frame h.checked n used]
    exact prior n used
  · simp only [hh] at prior
    intro n used
    rw [restored_frame_inputs_agree_at_each_authored_head_binder516 e.frame h.checked n used]
    exact prior n used

def restoreOriginalSelectedEvent516 {p : FullProblem} {q : I72.Request}
    (e : Event p.old.state q) (choice : SelectedEvent508 (p := p) e) :
    SelectedEvent508 (p := p) (restoreOriginalEventWithFiniteFrame516 e choice.node) :=
  ⟨choice.tape,choice.picked,choice.origin,choice.ordinal,choice.head,
    ⟨choice.node.checked,finite_frame_keeps_actual_captures_of_the_same_selected_head516 e choice.node⟩,
    choice.safeRaw⟩

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
