import Yulang.GeneralDeclarativeI65I74G16Journal530
import Yulang.GeneralDeclarativeI65I74G16FixtureSource530


set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalHandoff530
open StructuralWhere428 (SelectedLaw428)
open RetainedFull445 (eventRow)
open CommonRoleOutermostResolver (Tree)

/-- Reduction of the old *already retained* lanes to the successor law.
This is useful for a concrete C433 model control only; G16 does not
assume this stronger prior law when newly emitted rows constrain fit. -/
theorem earlier_already_retained_source_law_fits_its_literal_successor530
    {R : SourcePrimitives} (law : SelectedLaw428 R) {s q t o}
    (trace : SourceTrace R s q t o) (m : Model) (fit : Fits s m) :
    ∀ row ∈ traceRows530 trace, row.Means m := by
  refine SourceTrace.rec (R := R) (s := s)
    (motive_1 := fun _ _ _ tr => ∀ r ∈ traceRows530 tr, r.Means m)
    (motive_2 := fun _ _ forest => ∀ r ∈ forestRows530 forest, r.Means m)
    (motive_3 := fun _ _ => True)
    ?_ ?_ ?_ ?_ ?_ True.intro (fun _ _ _ _ _ _ => True.intro) trace
  · intros
    simp_all [traceRows530]
  · intros
    simp_all [traceRows530]
  · intro q needs trees e safe selected support kids _ accepted
    intro row member
    change row ∈ eventRows530 e ++ forestRows530 kids at member
    rcases List.mem_append.mp member with here|there
    · obtain ⟨i,same⟩ := List.mem_ofFn.mp here
      cases same
      exact (law selected m fit).2 i
    · exact accepted row there
  · intro r h
    exact (List.not_mem_nil h).elim
  · intro q t event qs ts first rest headOk tailOk r hit
    change r ∈ traceRows530 first ++ forestRows530 rest at hit
    exact (List.mem_append.mp hit).elim (headOk r) (tailOk r)

end Yulang.GeneralDeclarativeI65.I72.OriginalHandoff530


set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3000
namespace Yulang.GeneralDeclarativeI65.I72.OriginalHandoff530
open CommonNominalFullCarrier (Ty Equivalent subtype_refl)
open CommonRoleOutermostResolver (Summarizes Tree)
open WhereAssociated432 (ActualWhereTraceAt432 twoNamedWhereParentRule433 original_two_named_where_parent_local_law433)
open StructuralWhere428
open OriginalWhere529 (SameSourceWhere529)
open RetainedFull445 (FullProblem eventRow)
open OriginalHandoffFixture530

def actualFull530 : FullProblem := ⟨liftState state,wrapRequest⟩

noncomputable def actualPairSource530 : SameSourceWhere529 sameNamedRules actualFull530 wrapFrame :=
  ⟨actualParent,rfl,[],[.selected 57 [],.selected 58 []],
   real_parent_requested_root_is_safe432,.inr ⟨rfl,⟨originalTwoScope⟩⟩,.nil,exactBothWhere⟩

noncomputable def actualProducer530 : OriginalProducer530 actualPairSource530 binder parentOut :=
  ⟨actualBinderOrigin,by change binder ∈ [binder]; simp,.selected 57 [],.node 57 [],
    producerPacket.event,exactProducerTrace,(actual_sibling_selected_at_literal_second_ordinal433).1,
    .selected .nil (.selected rfl)⟩

noncomputable def actualParentUse530 : OriginalParentUse530 actualPairSource530 binder parentOut :=
  ⟨parentOutAt,actualParentLiteral530,by decide +kernel⟩

noncomputable def actualSibling530 : OriginalSiblingUse530 actualProducer530 :=
  ⟨1,by decide +kernel,siblingClause,rfl,⟨0,by decide +kernel⟩,⟨55,5,.var 9⟩,rfl,rfl,
    .selected 58 [],.node 58 [],siblingPacket.event,exactSiblingTrace,
    (actual_sibling_selected_at_literal_second_ordinal433).2,.selected .nil (.selected rfl)⟩

noncomputable def actualTwoRoutes530 : List (OriginalRoute530 actualPairSource530) :=
  [.parent actualProducer530 actualParentUse530,.sibling actualProducer530 actualSibling530]

def expectedParent530 : Check408.Write :=
  ⟨[72],0,0,⟨6,12⟩,.explicit parentOut,.node 4 [40] [.node 10 [0,2,9,4,4,4] []]⟩

def expectedActualTwoWires530 : List HandoffWire530 :=
  [⟨⟨[72],9,50,0,0,none,0⟩,producerPacket.retained.write,expectedParent530⟩,
   ⟨⟨[72],9,50,0,0,some 1,0⟩,producerPacket.retained.write,siblingPacket.retained.write⟩]

private theorem event_write_matches_real_pick_packet530 {p : Checker408.Problem}
    (a : ExplicitPick419.PickPacket p) (i : Fin p.root.demand.outputs.length) :
    eventWrite530 a.event i = a.retained.write := by
  rw [ExplicitPick419.one_output_is_zero419 p a.single i]
  rfl

theorem actual_original_C433_pair_builds_both_precise_handoff_wires530 :
    actualTwoRoutes530.map OriginalRoute530.wire = expectedActualTwoWires530 := by
  change [⟨⟨[72],9,50,0,0,none,0⟩,
      eventWrite530 producerPacket.event actualBinderOrigin.outputIndex,eventWrite530 actualParent parentOutAt⟩,
    ⟨⟨[72],9,50,0,0,some 1,0⟩,eventWrite530 producerPacket.event actualBinderOrigin.outputIndex,
      eventWrite530 siblingPacket.event actualSibling530.output⟩] = expectedActualTwoWires530
  rw [event_write_matches_real_pick_packet530 producerPacket,
    event_write_matches_real_pick_packet530 siblingPacket]
  rfl

theorem real_two_handoffs_accept_and_keep_three_origin_sites_even_when_two_share_target530 :
    checkHandoffTape530 (actualTwoRoutes530.map OriginalRoute530.wire) expectedActualTwoWires530 = true ∧
    (routeRows530 actualTwoRoutes530).map RetainedEquation.occurrence = [[72,0],[72],[72,0],[72,1]] ∧
    (routeRows530 actualTwoRoutes530).map RetainedEquation.target = [4,12,4,4] := by
  refine ⟨(check_handoff_tape_reflects_exact_order_length_and_both_typed_rows530 ..).mpr
    actual_original_C433_pair_builds_both_precise_handoff_wires530.symm,rfl,rfl⟩

/-- The actual post-state uses its original DFS once: parent, producer,
sibling. A route that reuses the producer is not another write. -/
theorem exact_original_pair_report_does_not_duplicate_two_route_references530 :
    (traceRows530 actualPairSource530.trace).map rowWrite530 =
      [expectedParent530,producerPacket.retained.write,siblingPacket.retained.write] := by
  rw [source_rows_encode_to_exact_original_DFS_writes530]
  change namedTraceWrites428 actualParentTrace = _
  exact source_report_keeps_parent_then_original_sibling_order433

theorem actual_two_handoffs_have_a_single_post_append_model530 :
    FitsFull (retainOriginalNamedWrites530 actualPairSource530) fittingModel := by
  apply (all_and_only_original_and_new_row_obligations_after_append530
    actualFull530.state (traceRows530 actualPairSource530.trace) fittingModel).mpr
  exact ⟨(fits_iff_fitsFull_liftState ..).mp child_receipt_control_has_fitting_model432,
    earlier_already_retained_source_law_fits_its_literal_successor530 two_child_source_named_law433
      actualPairSource530.trace fittingModel child_receipt_control_has_fitting_model432⟩

theorem real_sibling_actual_rows_agree_in_that_one_post_append_model530 :
    ∃ v w : Ty,
      (producerPacket.event.outputs actualBinderOrigin.outputIndex).receipt.actualEquation fittingModel = some (4,v) ∧
      (siblingPacket.event.outputs actualSibling530.output).receipt.actualEquation fittingModel = some (4,w) ∧
      Equivalent v w := by
  exact exact_original_successor_agrees_on_both_actual_sibling_receipts530 actualSibling530 fittingModel
    actual_two_handoffs_have_a_single_post_append_model530

end Yulang.GeneralDeclarativeI65.I72.OriginalHandoff530


set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3000
namespace Yulang.GeneralDeclarativeI65.I72.OriginalHandoff530
open OriginalHandoffFixture530
open OriginalWhere529 (wireOfOriginalClause529)

def actualParentWire530 : HandoffWire530 :=
  ⟨⟨[72],9,50,0,0,none,0⟩,producerPacket.retained.write,expectedParent530⟩

def actualSiblingWire530 : HandoffWire530 :=
  ⟨⟨[72],9,50,0,0,some 1,0⟩,producerPacket.retained.write,siblingPacket.retained.write⟩

def siblingSelfWire530 : HandoffWire530 :=
  {actualSiblingWire530 with address := {actualSiblingWire530.address with destinationClauseOrdinal := some 0}}

def relocatedSiblingWire530 : HandoffWire530 :=
  {actualSiblingWire530 with receiver := {actualSiblingWire530.receiver with occurrence := [72,0]}}

def wrongOriginalDeclWire530 : HandoffWire530 :=
  {actualSiblingWire530 with receiver := {actualSiblingWire530.receiver with declarationOrdinal := 1}}

def wrongOriginalOrdinalWire530 : HandoffWire530 :=
  {actualSiblingWire530 with receiver := {actualSiblingWire530.receiver with outputOrdinal := 1}}

theorem actual_two_siblings_share_the_literal_B6_payload_but_not_the_receipt530 :
    actualSiblingWire530.source.target.target = actualSiblingWire530.receiver.target.target ∧
    actualSiblingWire530.source.typedRhs = actualSiblingWire530.receiver.typedRhs ∧
    actualSiblingWire530.source.occurrence ≠ actualSiblingWire530.receiver.occurrence := by
  exact ⟨rfl,distinct_children_writes_have_equal_payload530,by decide +kernel⟩

theorem actual_G16_rejects_same_payload_wrong_binder_location_even_with_both_real_rows530 :
    checkHandoffTape530 (actualTwoRoutes530.map OriginalRoute530.wire)
      [actualParentWire530,siblingSelfWire530] = false := by
  rw [actual_original_C433_pair_builds_both_precise_handoff_wires530]
  have bad : checkHandoffWire530 actualSiblingWire530 siblingSelfWire530 = false :=
    matching_original_write_does_not_ignore_the_binder_route530 actualSiblingWire530 siblingSelfWire530 (by decide)
  change (checkHandoffWire530 actualParentWire530 actualParentWire530 &&
      (checkHandoffWire530 actualSiblingWire530 siblingSelfWire530 && true)) = false
  rw [bad]
  simp

theorem actual_G16_rejects_three_relocated_writes_with_the_same_typed_payload530 :
    checkHandoffTape530 (actualTwoRoutes530.map OriginalRoute530.wire)
      [actualParentWire530,relocatedSiblingWire530] = false ∧
    checkHandoffTape530 (actualTwoRoutes530.map OriginalRoute530.wire)
      [actualParentWire530,wrongOriginalDeclWire530] = false ∧
    checkHandoffTape530 (actualTwoRoutes530.map OriginalRoute530.wire)
      [actualParentWire530,wrongOriginalOrdinalWire530] = false := by
  rw [actual_original_C433_pair_builds_both_precise_handoff_wires530]
  have occ : checkHandoffWire530 actualSiblingWire530 relocatedSiblingWire530 = false :=
    same_target_and_payload_do_not_replace_the_physical_receiver530 actualSiblingWire530 relocatedSiblingWire530 (by decide +kernel)
  have decl : checkHandoffWire530 actualSiblingWire530 wrongOriginalDeclWire530 = false :=
    moving_the_same_payload_to_another_declaration_or_output_is_rejected530 actualSiblingWire530 wrongOriginalDeclWire530 (Or.inl (by decide +kernel))
  have ord : checkHandoffWire530 actualSiblingWire530 wrongOriginalOrdinalWire530 = false :=
    moving_the_same_payload_to_another_declaration_or_output_is_rejected530 actualSiblingWire530 wrongOriginalOrdinalWire530 (Or.inr (by decide +kernel))
  change ((checkHandoffWire530 actualParentWire530 actualParentWire530 &&
     (checkHandoffWire530 actualSiblingWire530 relocatedSiblingWire530 && true)) = false) ∧
    ((checkHandoffWire530 actualParentWire530 actualParentWire530 &&
     (checkHandoffWire530 actualSiblingWire530 wrongOriginalDeclWire530 && true)) = false) ∧
    ((checkHandoffWire530 actualParentWire530 actualParentWire530 &&
     (checkHandoffWire530 actualSiblingWire530 wrongOriginalOrdinalWire530 && true)) = false)
  rw [occ,decl,ord]
  simp

theorem actual_handoff_preserves_order_and_extent530 :
    checkHandoffTape530 (actualTwoRoutes530.map OriginalRoute530.wire)
      [actualSiblingWire530,actualParentWire530] = false ∧
    checkHandoffTape530 (actualTwoRoutes530.map OriginalRoute530.wire)
      [actualParentWire530] = false := by
  rw [actual_original_C433_pair_builds_both_precise_handoff_wires530]
  constructor
  · apply prefix_or_same_length_permutation_of_handoffs_is_not_accepted530
    intro moved
    have h := congrArg (fun xs : List HandoffWire530 => xs.head?.map (·.address.destinationClauseOrdinal)) moved
    change some (some 1) = some none at h
    cases h
  · apply prefix_or_same_length_permutation_of_handoffs_is_not_accepted530
    intro moved
    have h := congrArg List.length moved
    change (1 : Nat) = 2 at h
    omega

noncomputable def paddedAnonymousSiblingInput530 : HandoffReport530 :=
  let good := originalHandoffReport530 actualPairSource530 actualTwoRoutes530
  let sibling := wireOfOriginalClause529 wrapFrame 1 siblingClause
  let changeInput := {sibling with arguments := sibling.arguments ++ [(4,4,4)]}
  {good with diagnostic := {good.diagnostic with clauses :=
    [wireOfOriginalClause529 wrapFrame 0 authoredClause,changeInput]}}

theorem real_G16_rejects_a_fake_anonymous_input_even_with_exact_original_handoffs530 :
    paddedAnonymousSiblingInput530.handoffs = actualTwoRoutes530.map OriginalRoute530.wire ∧
    checkOriginalHandoffReport530 actualPairSource530 actualTwoRoutes530 paddedAnonymousSiblingInput530 = false := by
  refine ⟨rfl,names_or_typed_writes_cannot_authorize_a_forged_original_input530 actualPairSource530 actualTwoRoutes530 paddedAnonymousSiblingInput530 ?_⟩
  intro eq
  have h := congrArg (fun xs => (xs[1]?).map (fun c : OriginalWhere529.ClauseWire529 =>
    c.arguments.length)) eq
  change some 2 = some 1 at h
  cases h

end Yulang.GeneralDeclarativeI65.I72.OriginalHandoff530
