import Yulang.GeneralDeclarativeI65I74G21FixedRowPairAlignment545

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535.FixedEffect545
open FiniteWorklist (Path)

def alignedMeaning (x : Option (List (Nat × Nat))) (rows : RowAssignment539) : Prop :=
  match x with
  | none => False
  | some qs => ∀ q ∈ qs, rows q.1 = rows q.2

theorem any_aligned_child_of_interpreted_equal_vertices_is_itself_interpreted_equal
    {table : RowAwareTable539 n} (kinds : RowAwareKinds539 table) (rows : RowAssignment539)
    (p q : VertexPair n) (e : q ∈ pairEdges table p)
    (agree : InterpretedVertexSame539 table rows p.1 p.2) :
    InterpretedVertexSame539 table rows q.1 q.2 := by
  have localEq := (local_pair_check_is_exact_for_the_kind_and_payload_of_the_old_carrier
     table rows (InterpretedVertexSame539 table rows) p).mpr
    (model_interpreted_vertex_equivalence_is_closed_under_the_exact_typed_step539 kinds _ _ agree)
  cases hit : checkPair table p with
  | clash => simp [pairEdges,hit] at e
  | rows a b => simp [pairEdges,hit] at e
  | equalShape ps =>
    have eq : ∀ w ∈ ps, InterpretedVertexSame539 table rows w.1 w.2 := by simpa [hit,localDemand] using localEq
    exact eq q (by simpa [pairEdges,hit] using e)

theorem ordered_pair_paths_preserve_the_old_interpreted_equality
    {table : RowAwareTable539 n} (kinds : RowAwareKinds539 table) (rows : RowAssignment539)
    {p q : VertexPair n} (path : Path (pairEdges table) p q)
    (agree : InterpretedVertexSame539 table rows p.1 p.2) :
    InterpretedVertexSame539 table rows q.1 q.2 := by
  induction path with
  | nil => exact agree
  | cons edge tail ih =>
    exact ih (any_aligned_child_of_interpreted_equal_vertices_is_itself_interpreted_equal kinds rows _ _ edge agree)

theorem an_aligned_finite_graph_pair_reduces_exactly_to_its_list_of_written_row_equalities
    {table : RowAwareTable539 n} (kinds : RowAwareKinds539 table)
    (rows : RowAssignment539) (root : VertexPair n) :
    alignedMeaning (alignmentRows table root) rows ↔
      InterpretedVertexSame539 table rows root.1 root.2 := by
  let seen := inspectedPairs table root
  have path_iff (p : VertexPair n) : p ∈ seen ↔ Path (pairEdges table) root p :=
    each_inspected_pair_is_exactly_reachable_in_the_ordered_child_comparison table root p
  constructor
  · intro valid
    unfold alignmentRows at valid
    change alignedMeaning (if seen.all (pairNotClash table) then some (seen.filterMap (pairRows table)) else none) rows at valid
    split at valid
    · rename_i ok
      let r (a b : Fin n) := Path (pairEdges table) root (a,b)
      have step (a b : Fin n) (reach : r a b) : RowAwareNext539 table rows r a b := by
        have listed := (path_iff (a,b)).mpr reach
        have notBad := List.all_eq_true.mp ok _ listed
        apply (local_pair_check_is_exact_for_the_kind_and_payload_of_the_old_carrier table rows r (a,b)).mp
        cases h : checkPair table (a,b) with
        | clash => simp [pairNotClash,h] at notBad
        | rows x y =>
          change ∀ q ∈ seen.filterMap (pairRows table), rows q.1 = rows q.2 at valid
          have got : (x,y) ∈ seen.filterMap (pairRows table) := List.mem_filterMap.mpr
            ⟨(a,b),listed,by simp [pairRows,h]⟩
          exact valid (x,y) got
        | equalShape ps =>
          intro p hp
          have edge : p ∈ pairEdges table (a,b) := by simpa [pairEdges,h] using hp
          exact reach.append (.cons edge (.nil _))
      have refl : r root.1 root.2 := by cases root; exact .nil _
      have layer := step root.1 root.2 refl
      have kind : (table root.1).label.kind = (table root.2).label.kind := by
        cases a : (table root.1).label <;> cases b : (table root.2).label <;>
          try rfl
        all_goals simp [RowAwareNext539,a,b] at layer
      have obs := fun d =>
        a_stable_row_aware_step_preserves_regular_carrier_observations_at_every_depth539 step d _ _ refl
      exact ⟨kind,fun _ => carrier_equality_follows_from_identical_observations538 obs,
        fun _ => one_interpreted_row_aware_step_preserves_the_actual_row_payload539 layer⟩
    · exact False.elim valid
  · intro agree
    have need (v : VertexPair n) (listed : v ∈ seen) :
        localDemand (checkPair table v) rows (InterpretedVertexSame539 table rows) := by
      have eq := ordered_pair_paths_preserve_the_old_interpreted_equality kinds rows ((path_iff v).mp listed) agree
      exact (local_pair_check_is_exact_for_the_kind_and_payload_of_the_old_carrier _ _ _ _).mpr
        (model_interpreted_vertex_equivalence_is_closed_under_the_exact_typed_step539 kinds _ _ eq)
    have ok : seen.all (pairNotClash table) = true := by
      apply List.all_eq_true.mpr
      intro p hp
      have raw := need p hp
      cases h : checkPair table p <;> simp [pairNotClash,h,localDemand] at raw ⊢
    unfold alignmentRows
    change alignedMeaning (if seen.all (pairNotClash table) then some (seen.filterMap (pairRows table)) else none) rows
    rw [ite_eq_left ok]
    intro q hq
    obtain ⟨p,hp,qAt⟩ := List.mem_filterMap.mp hq
    have raw := need p hp
    cases h : checkPair table p <;> simp [pairRows,h,localDemand] at qAt raw
    cases qAt
    exact raw

end Yulang.G21OriginalKind535.FixedEffect545
