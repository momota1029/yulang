import Yulang.GeneralDeclarativeI65I74G21ErasureCoarsening538

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open CommonDeclaredNominalInspection (Registry)
open CommonRoleRegularGraph (successors)
open CommonRoleGraphBisimulation (ObservationallyEqual observe View)
open FiniteWorklist (Path)
open Yulang.QuotientObservation471 (ReturnsUpToEquality)

def reverseErasureGraph538 : SortedGraph537 4 := fun i =>
  (#v[.nominal 0 [(.value,1),(.value,2)],.nominal 0 [(.value,1),(.value,3)],
    .ground (.valueBase .bool),.ground (.valueBase .str)] : Vector (SortedNode537 4) 4).get i

def reverseErasureRegistry538 : Registry := [[⟨.value,.invariant⟩,⟨.value,.unused⟩]]

theorem absent_incoming_vertex_cannot_be_reached_from_a_distinct_vertex538
    {G : Fin n → List (Fin n)} {start last root : Fin n}
    (absent : ∀ x, root ∉ G x) (h : start ≠ root) (walk : Path G start last) :
    last ≠ root := by
  induction walk with
  | nil => exact h
  | @cons src middle dst edge _ ih =>
    exact ih (fun same => absent src (same ▸ edge))

theorem ground_color_on_an_unused_slot_still_separates_the_original_closed_vertices538 :
    ∀ i, ObservationallyEqual (sortedToGraph537 reverseErasureGraph538) i 0 → i = 0 := by
  have all : ∀ (i : Fin 4), i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide +kernel
  intro i equivalent
  rcases all i with rfl|rfl|rfl|rfl
  · rfl
  · have two := equivalent 2
    change View.nominal 0 [.nominal 0 [.cut,.cut],.scalar 2] =
      View.nominal 0 [.nominal 0 [.cut,.cut],.scalar 3] at two
    cases two
  · have one := equivalent 1
    change View.scalar 3 = View.nominal 0 [.cut,.cut] at one
    cases one
  · have one := equivalent 1
    change View.scalar 2 = View.nominal 0 [.cut,.cut] at one
    cases one

theorem erasing_unused_colors_can_create_a_quotient_return_without_an_actual_return_edge538 :
    ¬ ReturnsUpToEquality (sortedToGraph537 reverseErasureGraph538) 0 ∧
    ReturnsUpToEquality (erasedDeclaredGraph538 reverseErasureGraph538 reverseErasureRegistry538) 0 := by
  constructor
  · rintro ⟨child,edge,last,walk,eq⟩
    have noEdge : ∀ x : Fin 4, (0 : Fin 4) ∉ successors (sortedToGraph537 reverseErasureGraph538) x := by
      decide +kernel
    have childDistinct : child ≠ 0 := fun h => noEdge 0 (h ▸ edge)
    exact absent_incoming_vertex_cannot_be_reached_from_a_distinct_vertex538 noEdge childDistinct walk
      (ground_color_on_an_unused_slot_still_separates_the_original_closed_vertices538 last eq)
  · refine ⟨1,by decide +kernel,1,.nil _,?_⟩
    intro d
    cases d <;> rfl

theorem a_scoped_declared_return_does_not_imply_a_scoped_full_carrier_return538 :
    DeclaredUnrollReturns538 reverseErasureGraph538 reverseErasureRegistry538 0 ∧
    ¬ ReturnsToScopedCarrier538 (fun i => ⟨none,reverseErasureGraph538 i⟩) 0 := by
  have closed := (typed_graph_closure_is_exactly_total_and_kind_correct537 reverseErasureGraph538).mp (by decide +kernel)
  have registry := (declared_registry_check_reads_actual_arity_and_ordered_kinds538
    reverseErasureGraph538 reverseErasureRegistry538).mp (by decide +kernel)
  have r := erasing_unused_colors_can_create_a_quotient_return_without_an_actual_return_edge538
  refine ⟨(the_erased_graph_returns_exactly_to_equal_finite_declared_value_unrolls538 closed registry 0 rfl).mp r.2,?_⟩
  intro w
  exact r.1 ((exact_table_return_is_a_nonempty_walk_to_same_scoped_carrier538 closed 0).mpr w)

end Yulang.G21OriginalKind535
