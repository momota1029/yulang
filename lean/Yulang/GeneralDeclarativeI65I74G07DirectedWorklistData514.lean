import Yulang.GeneralDeclarativeI65I74G07PrecontractBoundaryControls513
import Yulang.FiniteWorklistRelative269

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open OpenTail414.FiniteClosure496 (Graph Contained Walk lookup run run_exact)
open FiniteWorklist (Path)

def outgoingLiteral514 (edges : List (Nat × Nat)) (a : Nat) : List Nat :=
  edges.filterMap fun (x,y) => if x = a then some y else none

theorem outgoing_literal_members_are_exactly_actual_directed_edges514
    (edges : List (Nat × Nat)) (a b : Nat) :
    b ∈ outgoingLiteral514 edges a ↔ lookup edges a b = true := by
  simp only [outgoingLiteral514,List.mem_filterMap,lookup,List.contains_iff_mem]
  constructor
  · rintro ⟨⟨x,y⟩,inside,h⟩
    by_cases eq : x = a
    · subst x
      simp at h
      subst y
      exact inside
    · simp [eq] at h
  · intro existsEdge
    exact ⟨(a,b),existsEdge,by simp⟩

def successorsFromStrictStart514 (edges : List (Nat × Nat)) (a : Nat) (u : Option Nat) :
    List (Option Nat) :=
  (outgoingLiteral514 edges (u.getD a)).map some

theorem every_augmented_worklist_step_is_a_real_edge_to_an_actual_name514
    (edges : List (Nat × Nat)) (a : Nat) (u v : Option Nat) :
    v ∈ successorsFromStrictStart514 edges a u ↔
      ∃ b, v = some b ∧ lookup edges (u.getD a) b = true := by
  simp only [successorsFromStrictStart514,List.mem_map,outgoing_literal_members_are_exactly_actual_directed_edges514]
  exact ⟨fun ⟨b,hit,eq⟩ => ⟨b,eq.symm,hit⟩,fun ⟨b,eq,hit⟩ => ⟨b,hit,eq.symm⟩⟩

private theorem augment_path_has_original_nonempty_walk_or_equal_endpoints514
    (edges : List (Nat × Nat)) (a : Nat) {u v : Option Nat} (p : Path (successorsFromStrictStart514 edges a) u v) :
    u = v ∨ Walk (lookup edges) (u.getD a) (v.getD a) := by
  induction p with
  | nil _ => exact .inl rfl
  | cons e _ ih =>
    obtain ⟨b,hb,edge⟩ := (every_augmented_worklist_step_is_a_real_edge_to_an_actual_name514 ..).mp e
    rw [hb] at ih
    rcases ih with eq|suffix
    · rw [← eq]
      exact .inr (.step edge)
    · exact .inr (.along (.step edge) suffix)

private theorem strict_original_walk_can_start_at_any_actual_copy_or_artificial_start514
    (edges : List (Nat × Nat)) (a : Nat) {x y : Nat} (p : Walk (lookup edges) x y) :
    ∀ u : Option Nat, u.getD a = x → Path (successorsFromStrictStart514 edges a) u (some y) := by
  induction p with
  | step e =>
    intro u value
    refine .cons ((every_augmented_worklist_step_is_a_real_edge_to_an_actual_name514 ..).mpr ⟨_,rfl,?_⟩) (.nil _)
    simpa only [value] using e
  | along _ _ first rest =>
    intro u value
    exact (first u value).append (rest (some _) rfl)

theorem paths_from_the_worklist_start_are_exactly_nonempty_original_directed_walks514
    (edges : List (Nat × Nat)) (a b : Nat) :
    Path (successorsFromStrictStart514 edges a) none (some b) ↔ Walk (lookup edges) a b := by
  constructor
  · intro p
    exact (augment_path_has_original_nonempty_walk_or_equal_endpoints514 edges a p).resolve_left (by simp)
  · intro p
    exact strict_original_walk_can_start_at_any_actual_copy_or_artificial_start514 edges a p none rfl

def strictWorklistScope514 (pool : List Nat) : List (Option Nat) :=
  none :: pool.eraseDups.map some

def strictWorklistReach514 (pool : List Nat) (edges : List (Nat × Nat)) (a : Nat) : List (Option Nat) :=
  FiniteWorklist.reachable (successorsFromStrictStart514 edges a) (strictWorklistScope514 pool).length none

theorem single_source_worklist_equals_the_old_finite_strict_directed_closure514
    (pool : List Nat) (edges : List (Nat × Nat)) (support : Contained (lookup edges) pool) (a b : Nat) :
    (some b ∈ strictWorklistReach514 pool edges a) ↔ run pool (lookup edges) a b = true := by
  have closed : FiniteWorklistRelative269.Closed (successorsFromStrictStart514 edges a) (strictWorklistScope514 pool) := by
    intro u _ v seen
    obtain ⟨x,rfl,edge⟩ := (every_augmented_worklist_step_is_a_real_edge_to_an_actual_name514 ..).mp seen
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x,List.mem_eraseDups.mpr (support _ _ edge).2,rfl⟩)
  rw [strictWorklistReach514,FiniteWorklistRelative269.reachable_exact _ _ closed _ _ (by exact List.mem_cons_self),
    paths_from_the_worklist_start_are_exactly_nonempty_original_directed_walks514,run_exact support]

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
