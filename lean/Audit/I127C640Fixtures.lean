import Yulang.GeneralDeclarativeI65I74SurfaceA2I127Proof640
import Audit.I126C635DirectFixture

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi

set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

private theorem top_fixture640 (p : PhysicalPair635)
    (again : ∀ v s inputMeaning demandMeaning, PhysicalAssignment635 p v s →
      ShapeAnchored635 p v inputMeaning demandMeaning →
      (RecoveredTypes635 p v inputMeaning demandMeaning ↔
        (solveWrittenInputs (physicalEdges635 p)).Models (fun _ _ => True) s)) :
    (solveWrittenInputs (physicalEdges635 p)).Models (fun _ _ => True) (fun _ => .top) ∧
      RecoveredTypes635 p (fun _ => .top) (fun _ => .top) (fun _ _ _ => .top) := by
  let v : PhysicalKey635 → RegularVal635 := fun _ => .top
  let s : Fin 8 → RegularVal635 := fun _ => .top
  let inputMeaning : InputSite → RegularVal635 := fun _ => .top
  let demandMeaning : Nat → Nat → HeadSite → RegularVal635 := fun _ _ _ => .top
  have assign : PhysicalAssignment635 p v s := fun _ _ => rfl
  have anchors : ShapeAnchored635 p v inputMeaning demandMeaning := fun _ => ⟨rfl,rfl⟩
  have written : RecoveredTypes635 p v inputMeaning demandMeaning := by
    intro _
    exact ⟨RegularInferenceModel.equivalent_refl _ _,
      RegularInferenceModel.equivalent_refl _ _, RegularInferenceModel.equivalent_refl _ _⟩
  have iff0 := again v s inputMeaning demandMeaning assign anchors
  have model := iff0.mp written
  exact ⟨model,iff0.mpr model⟩

private theorem nested_fixture_packet640 :
    ∃ c w p, check635 Nested631.file.emit.toUTF8 Nested631.file.consumerRow c w = true ∧
      recoverPhysical635 Nested631.file w 12 = some p := by
  have raw := raw635_of_frozen Nested631.nested_file_has_all_raw_premises
  obtain ⟨c,w,_,ok⟩ := written_and_physical_i127_holds640.1 _ _
    |>.1 Nested631.file Nested631.nested_file_is_canonical
      Nested631.proj Nested631.origin Nested631.leftShape Nested631.rightShape raw
  obtain ⟨p,h⟩ := concrete_nested_has_physical635
  have both := written_and_physical_i127_holds640.2 _ _ c w ok Nested631.file
    Nested631.proj Nested631.origin Nested631.leftShape Nested631.rightShape
    Nested631.nested_file_is_canonical raw 12
  exact ⟨c,w,p,ok,(both.1 p).mpr h⟩

/-- Apply the repaired B, rather than just its abstract-model component,
to the exact accepted nested source that refuted the old B. -/
theorem nested_repaired_b_replays640 :
    ∃ c w p, check635 Nested631.file.emit.toUTF8 Nested631.file.consumerRow c w = true ∧
      recoverPhysical635 Nested631.file w 12 = some p ∧
      (solveWrittenInputs (physicalEdges635 p)).Models (fun _ _ => True) (fun _ => .top) ∧
      RecoveredTypes635 p (fun _ => .top) (fun _ => .top) (fun _ _ _ => .top) := by
  obtain ⟨c,w,p,ok,found⟩ := nested_fixture_packet640
  have raw := raw635_of_frozen Nested631.nested_file_has_all_raw_premises
  have both := written_and_physical_i127_holds640.2 _ _ c w ok Nested631.file
    Nested631.proj Nested631.origin Nested631.leftShape Nested631.rightShape
    Nested631.nested_file_is_canonical raw 12
  have packet := (both.1 p).mp found
  exact ⟨c,w,p,ok,found,top_fixture640 p (both.2 p packet).2.2.2.2⟩

/-- The independently written direct-right recursive file exercises
the other physical order. Its graph bridge is repaired without changing
the K2 election. -/
theorem direct_right_repaired_b_replays640 :
    ∃ c w p, check635 directRight635.emit.toUTF8 directRight635.consumerRow c w = true ∧
      c.election = some .rejectedK2 ∧ recoverPhysical635 directRight635 w 12 = some p ∧
      (p.slot .actual 0).val = 1 ∧ (p.slot .actual 1).val = 0 ∧
      (solveWrittenInputs (physicalEdges635 p)).Models (fun _ _ => True) (fun _ => .top) ∧
      RecoveredTypes635 p (fun _ => .top) (fun _ => .top) (fun _ _ _ => .top) := by
  obtain ⟨c,w,p,ok,k2,found,l,r⟩ := direct_right_bytes_and_physical635
  have both := written_and_physical_i127_holds640.2 _ _ c w ok directRight635
    Nested631.proj Nested631.origin (.nominal "rose") directRightShape635
    direct_right_canonical635 direct_right_written635 12
  have packet := (both.1 p).mp found
  exact ⟨c,w,p,ok,k2,found,l,r,top_fixture640 p (both.2 p packet).2.2.2.2⟩

private theorem slot_actual_demand640 (p : PhysicalPair635) :
    p.slot .actual 0 ≠ p.slot .demand 0 := by
  intro h
  cases (physical_slot_injective635 p .actual 0 .demand 0 h).1

/-- Put the old counterexample assignment back on the literal accepted
nested input. It is not a physical transport of the all-top source
valuation. If instead the source valuation is transported from that
assignment, it fails the authored equalities and the repaired model
equivalence correctly rules out the model. -/
theorem nested_counterexample_is_scoped_out640 :
    ∃ c w p, check635 Nested631.file.emit.toUTF8 Nested631.file.consumerRow c w = true ∧
      recoverPhysical635 Nested631.file w 12 = some p ∧
      let bad : Fin 8 → RegularVal635 :=
        fun i => if i = p.slot .demand 0 then .top else .bottom
      ¬ PhysicalAssignment635 p (fun _ => .top) bad ∧
      ∃ v, PhysicalAssignment635 p v bad ∧ ¬ PhysicalMeaning635 p v ∧
        ¬ (solveWrittenInputs (physicalEdges635 p)).Models (fun _ _ => True) bad := by
  obtain ⟨c,w,p,ok,found⟩ := nested_fixture_packet640
  let bad : Fin 8 → RegularVal635 := fun i => if i = p.slot .demand 0 then .top else .bottom
  have d : bad (p.slot .demand 0) = .top := ite_eq_left rfl
  have a : bad (p.slot .actual 0) = .bottom := ite_eq_right (slot_actual_demand640 p)
  refine ⟨c,w,p,ok,found,?_,?_⟩
  · intro map
    have h := (map .actual 0).symm.trans a
    cases h
  · let v : PhysicalKey635 → RegularVal635 := fun k => bad (p.slot k.role k.position)
    have map : PhysicalAssignment635 p v bad := fun _ _ => rfl
    have hactual : v (p.key .actual 0) = .bottom := a
    have hdemand : v (p.key .demand 0) = .top := d
    have noWrite : ¬ PhysicalMeaning635 p v := by
      intro wm
      have badSub := (wm 0).1.2
      rw [hdemand,hactual] at badSub
      exact RegularValueTypes.top_not_bottom badSub
    have raw := raw635_of_frozen Nested631.nested_file_has_all_raw_premises
    have both := written_and_physical_i127_holds640.2 _ _ c w ok Nested631.file
      Nested631.proj Nested631.origin Nested631.leftShape Nested631.rightShape
      Nested631.nested_file_is_canonical raw 12
    have packet := (both.1 p).mp found
    have iff0 := (both.2 p packet).2.2.2.1 v bad map
    exact ⟨v,map,noWrite,fun h => noWrite (iff0.mpr h)⟩

/-- Even a valid physical assignment does not make an unrelated
interpretation into a written-shape anchor. The regular solver can still
accept that assignment; this makes the separate second guard observable. -/
theorem nested_altered_shape_anchor_is_outside_guard640 :
    ∃ c w p, check635 Nested631.file.emit.toUTF8 Nested631.file.consumerRow c w = true ∧
      recoverPhysical635 Nested631.file w 12 = some p ∧
      PhysicalAssignment635 p (fun _ => .top) (fun _ => .top) ∧
      ¬ ShapeAnchored635 p (fun _ => .top) (fun _ => .bottom) (fun _ _ _ => .top) ∧
      (solveWrittenInputs (physicalEdges635 p)).Models (fun _ _ => True) (fun _ => .top) := by
  obtain ⟨c,w,p,ok,found,model,_⟩ := nested_repaired_b_replays640
  refine ⟨c,w,p,ok,found,fun _ _ => rfl,?_,model⟩
  intro h
  have bad : (.top : RegularVal635) = .bottom := (h 0).1
  cases bad

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
