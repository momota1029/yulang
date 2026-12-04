import Yulang.GeneralDeclarativeI65I74SurfaceA2I126Physical635

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi

set_option maxHeartbeats 1600000

private theorem finTwo635 (i : Fin 2) : i = 0 ∨ i = 1 := by
  have h := i.isLt
  by_cases z : i.val = 0
  · exact Or.inl (Fin.ext z)
  · exact Or.inr (Fin.ext (by change i.val = 1; omega))

theorem physical_slot_injective635 (p : PhysicalPair635) (a : PortRole635) (i : Fin 2)
    (b : PortRole635) (k : Fin 2) (h : p.slot a i = p.slot b k) :
    a = b ∧ i = k := by
  rcases finTwo635 i with rfl | rfl <;> rcases finTwo635 k with rfl | rfl <;>
    cases a <;> cases b <;> by_cases ord : p.left.actual ≤ p.right.actual <;>
    simp [PhysicalPair635.slot,PhysicalPair635.actualOrder,ord] at h ⊢

theorem lift_physical_valuation635 (p : PhysicalPair635) (v : PhysicalKey635 → RegularVal635) :
    ∃ s, PhysicalAssignment635 p v s := by
  classical
  let s : Fin 8 → RegularVal635 := fun t =>
    if h : ∃ pair : PortRole635 × Fin 2, p.slot pair.1 pair.2 = t then
      let x := Classical.choose h
      v (p.key x.1 x.2)
    else .bottom
  refine ⟨s,?_⟩
  intro role i
  have he : ∃ pair : PortRole635 × Fin 2, p.slot pair.1 pair.2 = p.slot role i :=
    ⟨(role,i),rfl⟩
  have eq := physical_slot_injective635 p (Classical.choose he).1 (Classical.choose he).2
    role i (Classical.choose_spec he)
  dsimp only [s]
  rw [dite_eq_left he]
  simp only [eq.1,eq.2]

theorem read_physical_valuation635 (p : PhysicalPair635) (s : Fin 8 → RegularVal635) :
    ∃ v, PhysicalAssignment635 p v s :=
  ⟨fun k => s (p.slot k.role k.position),fun _ _ => rfl⟩

theorem physical_graph_models635 (p : PhysicalPair635) (v : PhysicalKey635 → RegularVal635)
    (s : Fin 8 → RegularVal635) (map : PhysicalAssignment635 p v s) :
    PhysicalMeaning635 p v ↔
      (solveWrittenInputs (physicalEdges635 p)).Models (fun _ _ => True) s := by
  rw [← written_position_solver_holds631 8]
  have lhs : PhysicalMeaning635 p v ↔
    (∀ i : Fin 2,
      RegularInferenceModel.Equivalent (fun _ _ => True) (s (p.slot .actual i)) (s (p.slot .demand i)) ∧
      RegularInferenceModel.Equivalent (fun _ _ => True) (s (p.slot .actual i)) (s (p.slot .actualAnchor i)) ∧
      RegularInferenceModel.Equivalent (fun _ _ => True) (s (p.slot .demand i)) (s (p.slot .demandAnchor i))) := by
    have mm (role : PortRole635) (i : Fin 2) := map role i
    simp only [PhysicalMeaning635,mm]
  rw [lhs]
  let M := RegularInferenceModel.model Unit () (fun _ _ => ()) (fun _ _ => True)
  have pack (i : Fin 2) :
      (RegularInferenceModel.Equivalent (fun _ _ => True) (s (p.slot .actual i)) (s (p.slot .demand i)) ∧
      RegularInferenceModel.Equivalent (fun _ _ => True) (s (p.slot .actual i)) (s (p.slot .actualAnchor i)) ∧
      RegularInferenceModel.Equivalent (fun _ _ => True) (s (p.slot .demand i)) (s (p.slot .demandAnchor i))) =
      ((M.subTy (s (p.slot .actual i)) (s (p.slot .demand i)) ∧
        M.subTy (s (p.slot .demand i)) (s (p.slot .actual i))) ∧
       (M.subTy (s (p.slot .actual i)) (s (p.slot .actualAnchor i)) ∧
        M.subTy (s (p.slot .actualAnchor i)) (s (p.slot .actual i))) ∧
       (M.subTy (s (p.slot .demand i)) (s (p.slot .demandAnchor i)) ∧
        M.subTy (s (p.slot .demandAnchor i)) (s (p.slot .demand i)))) := rfl
  simp only [pack]
  have both (T : Fin 2 → Prop) : (∀ i,T i) ↔ T 0 ∧ T 1 :=
    ⟨fun h => ⟨h 0,h 1⟩,fun h i => by rcases finTwo635 i with rfl | rfl; exact h.1; exact h.2⟩
  rw [both]
  simp [AuthoredInputsHold,physicalEdges635,M,and_assoc]

theorem anchored_physical_graph_models635 (p : PhysicalPair635) (v : PhysicalKey635 → RegularVal635)
    (s : Fin 8 → RegularVal635)
    (inputMeaning : InputSite → RegularVal635)
    (demandMeaning : Nat → Nat → HeadSite → RegularVal635)
    (map : PhysicalAssignment635 p v s)
    (anchors : ShapeAnchored635 p v inputMeaning demandMeaning) :
    RecoveredTypes635 p v inputMeaning demandMeaning ↔
      (solveWrittenInputs (physicalEdges635 p)).Models (fun _ _ => True) s := by
  have interpretation : PhysicalMeaning635 p v ↔ RecoveredTypes635 p v inputMeaning demandMeaning := by
    simp [PhysicalMeaning635,RecoveredTypes635,fun i => (anchors i).1,fun i => (anchors i).2]
  exact interpretation.symm.trans (physical_graph_models635 p v s map)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
