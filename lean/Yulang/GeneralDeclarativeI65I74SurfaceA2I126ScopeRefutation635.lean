import Yulang.GeneralDeclarativeI65I74SurfaceA2I126Link635
import Yulang.GeneralDeclarativeI65I74SurfaceA2I124MultiNestedPremises631

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi

set_option maxHeartbeats 2300000
set_option maxRecDepth 9000

/-- The variable-free world in the antecedent is harmless; failing to
parenthesize the model equivalence instead allows this alien valuation to
be tested against the real graph. -/
theorem unscoped_assignment_clause_refuted635 (p : PhysicalPair635) :
    ¬ (∀ v s, PhysicalAssignment635 p v s → PhysicalMeaning635 p v ↔
      (solveWrittenInputs (physicalEdges635 p)).Models (fun _ _ => True) s) := by
  intro wrong
  let v : PhysicalKey635 → RegularVal635 := fun _ => .top
  let s : Fin 8 → RegularVal635 :=
    fun i => if i = p.slot .demand 0 then .top else .bottom
  have good : PhysicalMeaning635 p v := by
    intro _
    exact ⟨RegularInferenceModel.equivalent_refl _ _,
      RegularInferenceModel.equivalent_refl _ _,RegularInferenceModel.equivalent_refl _ _⟩
  have model := (wrong v s).mp (fun _ => good)
  have h := (written_position_solver_holds631 8 (physicalEdges635 p) s).mpr model
  let first : SourceEquality 8 :=
    ⟨0,(p.writtenActual 0).bytes,p.slot .actual 0,p.slot .demand 0,.ordinaryValue⟩
  have firstMem : first ∈ physicalEdges635 p := by simp [first,physicalEdges635]
  have dir := (h first firstMem).2
  have distinct : p.slot .actual 0 ≠ p.slot .demand 0 := by
    intro eq
    have impossible := (physical_slot_injective635 p .actual 0 .demand 0 eq).1
    contradiction
  change RegularInferenceModel.Subtype (fun _ _ : Unit => True)
    (s (p.slot .demand 0)) (s (p.slot .actual 0)) at dir
  simp only [s,ite_eq_left rfl,ite_eq_right distinct] at dir
  exact RegularValueTypes.top_not_bottom dir

theorem concrete_nested_has_physical635 :
    ∃ pair, AuthPhysical635 Nested631.file Nested631.leftShape Nested631.rightShape 12 pair := by
  let f := Nested631.file
  let d := Nested631.good
  let ro := Nested631.viewer
  have head : MultiHeadWritten f 12 d 11 ro :=
    ⟨rfl,(multiRole_lookup_iff f "Visit" 11 ro).mp (by decide),rfl,rfl⟩
  obtain ⟨a,b,h⟩ : ∃ a b, physicalDemands635 f 12 d = some (a,b) := by
    exact ⟨_,_,rfl⟩
  refine ⟨⟨12,11,port f 0 Nested631.leftShape,port f 1 Nested631.rightShape,a,b⟩,
    d,11,ro,.record "n" (.var "a"),.nominal "rose",.captureOrMatch,.captureOrMatch,head,rfl,
    .recordValue "n" (.capture "a" _),.nominalEqual "rose",by decide,by decide,a,b,h,rfl⟩

/-- Refutation of the published B quantifier. The written file carries
an actual eligible declaration and a checked report, not an empty or
malformed-source counterexample. -/
theorem frozen_physical_model_bridge_refuted635 : ¬ ScopedPhysicalModelBridgeI126635 := by
  intro claim
  have raw := raw635_of_frozen Nested631.nested_file_has_all_raw_premises
  obtain ⟨c,w,_,accepted⟩ := (written_only_i126_holds635 _ _).1
    Nested631.file Nested631.nested_file_is_canonical Nested631.proj Nested631.origin
    Nested631.leftShape Nested631.rightShape raw
  obtain ⟨pair,auth⟩ := concrete_nested_has_physical635
  have forbidden := (claim _ _ c w accepted Nested631.file Nested631.proj Nested631.origin
    Nested631.leftShape Nested631.rightShape Nested631.nested_file_is_canonical raw 12).2 pair auth
  exact unscoped_assignment_clause_refuted635 pair forbidden.2.2.2.1

theorem frozen_i126_combined_refuted635 : ¬ ScopedWrittenAndPhysicalI126635 :=
  fun h => frozen_physical_model_bridge_refuted635 h.2

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
