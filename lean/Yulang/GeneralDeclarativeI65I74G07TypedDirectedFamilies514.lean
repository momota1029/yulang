import Yulang.GeneralDeclarativeI65I74G07FullSccC415Packet514

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508.LegacyFixture511
open Checker408 (Problem)
open GeneralDeclarativeHead320 (Models)
open CommonNominalFullCarrier (Ty subtype_refl)
open OpenTail414 (boundGenerators496 boundNames496)
open OpenTail414.FiniteClosure496 (lookup run)

def intSideName514 (n : Nat) : Prop := n = 1 ∨ 100 ≤ n

theorem every_actual_int_side_name_has_the_same_ordinary_int_value514 (n : Nat) (h : intSideName514 n) :
    (connectedTypedAssignment513 n).1 = (.base .int : Ty) := by
  rcases h with rfl|large
  · rfl
  · simp [connectedTypedAssignment513,large]

def typedDirectedOrdinary514 (edges : List (Nat × Nat)) : Raw511 :=
  let old := connectedPaddedOrdinary513 0
  {old with normal := {old.normal with intervals := edges}}

theorem every_admissible_typed_directed_fixture_has_an_ordinary_model514
    (edges : List (Nat × Nat)) (h : ∀ e ∈ edges, intSideName514 e.1 ∧ intSideName514 e.2) :
    Models (typedDirectedOrdinary514 edges) connectedTypedAssignment513 := by
  have old := the_genuinely_connected_authored_chain_has_an_ordinary_model_for_every_length513 0
  refine ⟨⟨old.1.1,?_⟩,old.2⟩
  intro edge seen
  obtain ⟨first,last⟩ := h edge seen
  rw [every_actual_int_side_name_has_the_same_ordinary_int_value514 _ first,
    every_actual_int_side_name_has_the_same_ordinary_int_value514 _ last]
  exact subtype_refl _

def firstIntRingPoint514 (i : Nat) : Nat := if i = 0 then 1 else 100+i

def firstDirectedIntRing514 (n : Nat) : List (Nat × Nat) :=
  (List.range (n+3)).map fun i => (firstIntRingPoint514 i,firstIntRingPoint514 ((i+1)%(n+3)))

def nextDirectedIntRing514 (n : Nat) : List (Nat × Nat) :=
  (List.range (n+3)).map fun i => (100000+i,100000+(i+1)%(n+3))

def typedOneWayWithTwoRings514 (n : Nat) : List (Nat × Nat) :=
  firstDirectedIntRing514 n ++ nextDirectedIntRing514 n ++ [(1,100000),(100000,900000)]

def typedOnlyOneWayChain514 (n : Nat) : List (Nat × Nat) :=
  (List.range (n+1)).map fun i => (firstIntRingPoint514 i,firstIntRingPoint514 (i+1))

private theorem each_ring_point_is_actual_int_side514 (i : Nat) : intSideName514 (firstIntRingPoint514 i) := by
  by_cases z : i = 0
  · simp [firstIntRingPoint514,z,intSideName514]
  · unfold firstIntRingPoint514
    rw [ite_eq_right z]
    exact Or.inr (by omega)

theorem the_two_directed_rings_and_one_way_bridge_are_typed_for_every_length514 (n : Nat) :
    Models (typedDirectedOrdinary514 (typedOneWayWithTwoRings514 n)) connectedTypedAssignment513 := by
  apply every_admissible_typed_directed_fixture_has_an_ordinary_model514
  intro edge hit
  simp only [typedOneWayWithTwoRings514,List.mem_append] at hit
  rcases hit with (first|next)|bridge
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp first
    exact ⟨each_ring_point_is_actual_int_side514 _,each_ring_point_is_actual_int_side514 _⟩
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp next
    exact ⟨Or.inr (by omega),Or.inr (by omega)⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at bridge
    rcases bridge with rfl|rfl <;> exact ⟨by unfold intSideName514; omega,by unfold intSideName514; omega⟩

theorem the_plain_one_way_chain_is_typed_for_every_length514 (n : Nat) :
    Models (typedDirectedOrdinary514 (typedOnlyOneWayChain514 n)) connectedTypedAssignment513 := by
  apply every_admissible_typed_directed_fixture_has_an_ordinary_model514
  intro edge hit
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hit
  exact ⟨each_ring_point_is_actual_int_side514 i,each_ring_point_is_actual_int_side514 (i+1)⟩

def authoredTwoRingsC415514 (n : Nat) : Option Problem :=
  build [parent,child] (typedDirectedOrdinary514 (typedOneWayWithTwoRings514 n))

def authoredLiteralChainC415514 (n : Nat) : Option Problem :=
  build [parent,child] (typedDirectedOrdinary514 (typedOnlyOneWayChain514 n))

theorem two_actually_typed_rings_have_mutual_paths_but_no_reverse_bridge_or_spurious_terminal_loop514 :
    let s := typedDirectedOrdinary514 (typedOneWayWithTwoRings514 0)
    let t := fullSCCCachedStrictRows514 (boundNames496 s) (boundGenerators496 s)
    let pre := precontractLiteralDirectedTable513 (boundNames496 s) (boundGenerators496 s)
    pre.classNames.length = 7 ∧ t.classKeys.length = 3 ∧
      t.read 1 102 = true ∧ t.read 102 1 = true ∧
      t.read 100000 100002 = true ∧ t.read 100002 100000 = true ∧
      t.read 1 900000 = true ∧ t.read 100000 1 = false ∧ t.read 900000 900000 = false := by decide +kernel

theorem authored_two_rings_keep_the_original_parent_and_where_occurrence_under_full_scc514 :
    ((authoredTwoRingsC415514 0).bind fun p =>
      ((computeFullSccC415Packet514 p).bind (replaySparseC415Direct511 p)).map fun v =>
        (v.rows.residual,v.parent.event.kids.map GeneralDeclarativeI65.Request.occurrence,
          v.parent.candidate.ordinal,v.child.candidate.ordinal)) = some (3,[[61,0]],0,1) :=
  by decide +kernel

theorem authored_one_way_chain_keeps_the_original_parent_and_where_occurrence_under_full_scc514 :
    ((authoredLiteralChainC415514 4).bind fun p =>
      ((computeFullSccC415Packet514 p).bind (replaySparseC415Direct511 p)).map fun v =>
        (v.rows.residual,v.parent.event.kids.map GeneralDeclarativeI65.Request.occurrence,
          v.parent.candidate.ordinal,v.child.candidate.ordinal)) = some (3,[[61,0]],0,1) :=
  by decide +kernel

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508.LegacyFixture511
