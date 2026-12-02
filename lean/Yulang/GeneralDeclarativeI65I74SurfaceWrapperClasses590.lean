import Yulang.GeneralDeclarativeI65I74SurfaceRawVsSolvedPaths590

/-! Exact observation classes of the actual solved four-node wrapper.
The nominal list remains distinct from the three structural nodes. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
namespace Joint590

open CommonRoleRegularGraph
open CommonRoleGraphBisimulation
open SolvedReceiver584

theorem nonreceiver_wrapper_slot_is_a_payload_slot (n : Fin 4) (notRec : n ≠ receiverNode) :
    ∃ i : Fin 3, n = embed i := by
  have bound := n.isLt
  have ne : n.val ≠ 3 := fun h => notRec (Fin.ext h)
  have p : n.val < 3 := by omega
  exact ⟨⟨n.val,p⟩,Fin.ext rfl⟩

theorem wrapper_observation_classes_are_exactly_nominal_and_payload
    (a : ValueComponent) (ctor : Nat) (i j : Fin 4) :
    ObservationallyEqual (wrap (fromKnownCache a) ctor) i j ↔
      (i = receiverNode ↔ j = receiverNode) := by
  by_cases ir : i = receiverNode <;> by_cases jr : j = receiverNode
  · subst i
    subst j
    exact ⟨fun _ => Iff.rfl,fun _ _ => rfl⟩
  · subst i
    obtain ⟨j0,rfl⟩ := nonreceiver_wrapper_slot_is_a_payload_slot j jr
    constructor
    · intro equal
      have atHead := equal 1
      simp [observe,actual_wrapper_has_its_literal_nominal_position,
        payload_in_wrapper_preserves_exact_written_field] at atHead
    · intro same
      exact False.elim (jr (same.mp rfl))
  · subst j
    obtain ⟨i0,rfl⟩ := nonreceiver_wrapper_slot_is_a_payload_slot i ir
    constructor
    · intro equal
      have atHead := equal 1
      simp [observe,actual_wrapper_has_its_literal_nominal_position,
        payload_in_wrapper_preserves_exact_written_field] at atHead
    · intro same
      exact False.elim (ir (same.mpr rfl))
  · obtain ⟨i0,rfl⟩ := nonreceiver_wrapper_slot_is_a_payload_slot i ir
    obtain ⟨j0,rfl⟩ := nonreceiver_wrapper_slot_is_a_payload_slot j jr
    refine ⟨fun _ => ⟨fun h => False.elim (ir h),fun h => False.elim (jr h)⟩,fun _ d => ?_⟩
    cases d with
    | zero => rfl
    | succ d => simp only [observe,payload_in_wrapper_preserves_exact_written_field]

theorem wrapper_bisimulation_keeps_the_two_exact_classes
    (a : ValueComponent) (ctor : Nat) (i j : Fin 4) :
    bisimilar (wrap (fromKnownCache a) ctor) i j = true ↔
      (i = receiverNode ↔ j = receiverNode) := by
  have closed (n : Fin 4) : wrap (fromKnownCache a) ctor n ≠ .unresolved := by
    by_cases ir : n = receiverNode
    · subst n
      intro h
      rw [actual_wrapper_has_its_literal_nominal_position] at h
      contradiction
    · obtain ⟨k,rfl⟩ := nonreceiver_wrapper_slot_is_a_payload_slot n ir
      intro h
      rw [payload_in_wrapper_preserves_exact_written_field] at h
      contradiction
  exact (bisimilar_iff_observations _ closed _ _).trans
    (wrapper_observation_classes_are_exactly_nominal_and_payload _ _ _ _)

theorem only_the_structural_class_is_read_as_regular_in_the_wrapper
    (a : ValueComponent) (ctor : Nat) (n : Fin 4) :
    regularAt (wrap (fromKnownCache a) ctor) n = true ↔ n ≠ receiverNode := by
  let g := wrap (fromKnownCache a) ctor
  have nRec : regularAt g receiverNode = false :=
    nominal_not_regular g receiverNode ctor [embed itemNode]
      (actual_wrapper_has_its_literal_nominal_position _ _)
  constructor
  · intro yes eq
    subst n
    change regularAt g receiverNode = true at yes
    rw [nRec] at yes
    contradiction
  · intro nr
    have notRetRec : embed retNode ≠ receiverNode := by decide
    have same := (wrapper_bisimulation_keeps_the_two_exact_classes a ctor n (embed retNode)).mpr
      ⟨fun e => False.elim (nr e),fun e => False.elim (notRetRec e)⟩
    have retShape := payload_in_wrapper_preserves_exact_written_field a ctor retNode
    have loop : StructuralCycleAt g (embed retNode) :=
      ⟨a.nextLabel,[embed retNode],retShape,embed retNode,List.mem_cons_self,.nil _⟩
    obtain ⟨i,rfl⟩ := nonreceiver_wrapper_slot_is_a_payload_slot n nr
    exact (regular_at_exact g _).mpr (.inr
      ⟨⟨a.nextLabel,[embed retNode],payload_in_wrapper_preserves_exact_written_field a ctor i⟩,
        embed retNode,loop,(bisimilar_exact g _ _).mp same⟩)

end Joint590
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
