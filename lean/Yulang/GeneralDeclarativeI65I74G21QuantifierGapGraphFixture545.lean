import Yulang.GeneralDeclarativeI65I74G21CapturedActualGraphNoReturn545
import Yulang.GeneralDeclarativeI65I74G21OneOccurrenceNoSeparator545

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 20000
set_option maxHeartbeats 7500000
namespace Yulang.G21OriginalKind535.FixedEffect545
open CommonDeclaredNominalInspection (Kind)
open CommonRoleRegularGraph (successors)
open CommonRoleGraphBisimulation (observe View)
open FiniteWorklist (Path)

def swapNominal545 (i j k : Fin 7) : RowAwareLabel539 7 :=
  .nominal 9 [(.row,i),(.row,j),(.row,k),(.value,1),(.value,2),(.value,3)]

def quantifiedGraph : RowAwareTable539 7 := fun i =>
  ⟨none,(#v[swapNominal545 4 5 6,swapNominal545 5 4 6,swapNominal545 6 5 4,
    swapNominal545 4 6 5,.namedRow 0,.namedRow 1,.namedRow 2] :
    Vector (RowAwareLabel539 7) 7).get i⟩

theorem the_abstract_swap_graph_is_kind_correct :
    RowAwareKinds539 quantifiedGraph := by
  have checked : checkSortedClosure537 (fun i => (rowAwareShape539 quantifiedGraph i).label) = true := by decide
  have cert := (typed_graph_closure_is_exactly_total_and_kind_correct537 _).mp checked
  intro i key kids node e included
  have h := cert i
  change completeSortedNode537 (fun j => (rowAwareShape539 quantifiedGraph j).label)
    (quantifiedGraph i).label.toShape at h
  rw [node] at h
  have kind := h e included
  change (quantifiedGraph e.2).label.toShape.kind = e.1 at kind
  cases observed : (quantifiedGraph e.2).label <;>
    simpa [observed,RowAwareLabel539.toShape,RowAwareLabel539.kind,SortedNode537.kind,GroundColor537.kind] using kind

theorem individual_returns_exist_in_every_singleton_anchor_model_of_the_swap_graph
    (r : Rows) (valid : fits oneAnchorBounds r (supportRows oneAnchorTable)) :
    ReturnsInInterpretedRows539 quantifiedGraph (fun _ => 0) r 0 := by
  have read1 : alignmentRows quantifiedGraph (1,0) = some [(0,0),(1,1),(2,2),(0,1),(1,0)] := by decide
  have read2 : alignmentRows quantifiedGraph (2,0) = some [(2,2),(0,0),(0,2),(1,1),(2,0)] := by decide
  have read3 : alignmentRows quantifiedGraph (3,0) = some [(2,2),(1,1),(1,2),(2,1),(0,0)] := by decide
  rcases every_actual_fit_of_the_single_anchor_identifies_at_least_one_pair_of_the_three_rows r valid with h|h|h
  · refine ⟨1,by decide,1,.nil _,?_⟩
    apply (an_aligned_finite_graph_pair_reduces_exactly_to_its_list_of_written_row_equalities
      the_abstract_swap_graph_is_kind_correct r (1,0)).mp
    rw [read1]
    intro p hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl
    all_goals first | rfl | exact h | exact h.symm
  · refine ⟨2,by decide,2,.nil _,?_⟩
    apply (an_aligned_finite_graph_pair_reduces_exactly_to_its_list_of_written_row_equalities
      the_abstract_swap_graph_is_kind_correct r (2,0)).mp
    rw [read2]
    intro p hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl
    all_goals first | rfl | exact h | exact h.symm
  · refine ⟨3,by decide,3,.nil _,?_⟩
    apply (an_aligned_finite_graph_pair_reduces_exactly_to_its_list_of_written_row_equalities
      the_abstract_swap_graph_is_kind_correct r (3,0)).mp
    rw [read3]
    intro p hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl
    all_goals first | rfl | exact h | exact h.symm

def soundGapModel := {r : Rows // fits oneAnchorBounds r (supportRows oneAnchorTable)}

private def headCode : View → Nat
  | .scalar c => c+1
  | _ => 0

private def seenOrdinals : View → List Nat
  | .nominal _ as => as.take 3 |>.map headCode
  | _ => []

theorem the_same_swap_graph_has_no_single_return_walk_shared_by_all_singleton_anchor_models :
    ¬ (∃ a ∈ writtenGraphEdges quantifiedGraph 0, ∃ last,
      Path (writtenGraphEdges quantifiedGraph) a last ∧
      ∀ r : soundGapModel, InterpretedVertexSame539 quantifiedGraph r.val last 0) := by
  intro ⟨a,ha,last,walk,same⟩
  have atLast := (a_return_candidate_is_exactly_the_end_of_a_nonempty_written_walk _ _ _).mpr ⟨a,ha,walk⟩
  have live : Nonempty soundGapModel := ⟨⟨selectOnlyRow 0,each_named_row_can_be_the_only_nonempty_row_in_an_actual_fit 0⟩⟩
  have contract : UniversalColorContract quantifiedGraph (fun (m : soundGapModel) => m.val) id := by
    intro i j x y _ _
    constructor
    · intro eq; change x = y at eq; subst y; intro _; rfl
    · intro yes
      by_cases same : x = y
      · exact same
      · obtain ⟨r,ok,fail⟩ := any_distinct_pair_of_row_names_can_be_separated_in_an_actual_fit_of_the_single_anchor x y same
        exact False.elim (fail (yes ⟨r,ok⟩))
  have obs := (fixed_effect_universal_graph_equals_all_interpreted_models_without_a_single_separator
    live the_abstract_swap_graph_is_kind_correct contract last 0).mpr same
  have sep : ∀ v ∈ returnCandidates quantifiedGraph 0,
    seenOrdinals (observe (rowAwareGraph539 quantifiedGraph id) 2 v) ≠
    seenOrdinals (observe (rowAwareGraph539 quantifiedGraph id) 2 0) := by decide
  exact sep last atLast (congrArg seenOrdinals (obs 2))

end Yulang.G21OriginalKind535.FixedEffect545
