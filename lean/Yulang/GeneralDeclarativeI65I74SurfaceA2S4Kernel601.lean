import Yulang.GeneralDeclarativeI65I74SurfaceA2S4Positive601
import Yulang.RegularSchemeInference

/-! The actual §10.21 saturation recipe for a single written field with
optional actual return/item aliasing. The field label itself is retained
in the graph, even when changing it leaves the finite cache unchanged. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S4.Kernel
open NestedValueSolver
open RegularValueTypes

def fieldGraph (ret rhs : Fin n) (label : Nat) : NestedValueSolver.Graph n Unit :=
  fun i => if i = rhs then .record [(label,ret)] else .var

def rowCheck : Unit → Unit → Bool := fun _ _ => true
def rowOrder : Unit → Unit → Prop := fun _ _ => True

theorem actual_one_field_inspection_keeps_arity_and_edges (ret rhs : Fin n)
    (l k : Nat) (i j : Fin n) :
    inspect (fieldGraph ret rhs l i) (fieldGraph ret rhs l j) =
      inspect (fieldGraph ret rhs k i) (fieldGraph ret rhs k j) := by
  by_cases hi : i = rhs
  · by_cases hj : j = rhs
    · simp [fieldGraph,hi,hj,inspect,recordCompatible,lookupField,recordEdges]
    · simp [fieldGraph,hi,hj,inspect]
  · by_cases hj : j = rhs
    · simp [fieldGraph,hi,hj,inspect]
    · simp [fieldGraph,hi,hj,inspect]

private theorem single_field_rules_label_independent (ret rhs : Fin n)
    (l k : Nat) (es : List (Edge n)) :
    rules (fieldGraph ret rhs l) es = rules (fieldGraph ret rhs k) es := by
  have ctor : constructorRules (fieldGraph ret rhs l) = constructorRules (fieldGraph ret rhs k) := by
    funext e
    simp [constructorRules,actual_one_field_inspection_keeps_arity_and_edges ret rhs l k e.1 e.2]
  have var : variableRules (fieldGraph ret rhs l) = variableRules (fieldGraph ret rhs k) := by
    funext i
    by_cases hit : i = rhs <;> simp [variableRules,fieldGraph,hit]
  simp [rules,ctor,var]

theorem actual_single_field_solver_cache_label_independent (ret rhs : Fin n)
    (l k : Nat) (es : List (Edge n)) :
    solve rowCheck (fieldGraph ret rhs l) es = solve rowCheck (fieldGraph ret rhs k) es := by
  have sats : saturate (fieldGraph ret rhs l) es = saturate (fieldGraph ret rhs k) es := by
    unfold saturate
    rw [single_field_rules_label_independent ret rhs l k es]
  have test (edges : List (Edge n)) : consistent rowCheck (fieldGraph ret rhs l) edges =
      consistent rowCheck (fieldGraph ret rhs k) edges := by
    simp only [consistent,actual_one_field_inspection_keeps_arity_and_edges ret rhs l k]
  simp only [solve,sats,test]

def twoEdges : List (Edge 2) := [(1,0)]
def threeEdges : List (Edge 3) := [(1,0),(0,2),(2,0)]
def twoCache : List (Edge 2) := [(1,0)]
def threeCache : List (Edge 3) := [(2,2),(0,0),(2,0),(1,2),(1,0),(0,2)]

theorem actual_unaliased_rec_and_aliased_rec_compute_the_expected_caches (l : Nat) :
    solve rowCheck (fieldGraph 0 1 l) twoEdges = some twoCache ∧
    solve rowCheck (fieldGraph 0 1 l) threeEdges = some threeCache := by
  constructor
  · rw [actual_single_field_solver_cache_label_independent 0 1 l 0 twoEdges]
    rfl
  · rw [actual_single_field_solver_cache_label_independent 0 1 l 0 threeEdges]
    rfl

theorem actual_regular_schemes_for_arbitrary_original_field (l : Nat) :
    RegularSchemeInference.infer rowCheck (fieldGraph 0 1 l) twoEdges 0 =
      some ⟨fieldGraph 0 1 l,twoCache,0⟩ ∧
    RegularSchemeInference.infer rowCheck (fieldGraph 0 1 l) threeEdges 2 =
      some ⟨fieldGraph 0 1 l,threeCache,2⟩ := by
  have c := actual_unaliased_rec_and_aliased_rec_compute_the_expected_caches l
  unfold RegularSchemeInference.infer
  rw [c.1,c.2]
  exact ⟨rfl,rfl⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S4.Kernel
