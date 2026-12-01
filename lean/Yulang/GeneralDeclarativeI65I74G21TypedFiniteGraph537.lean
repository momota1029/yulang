import Yulang.GeneralDeclarativeI65I74G21GroundedStarGraph537

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open CommonDeclaredNominalInspection (Kind)
open CommonRoleRegularGraph (Graph Node)
open CommonRoleGraphBisimulation (ObservationallyEqual observe View)
open Yulang.QuotientObservation471 (ReturnsUpToEquality Wire replay)

inductive SortedNode537 (n : Nat) where
  | unresolved (expected : Kind)
  | ground (color : GroundColor537)
  | nominal (name : Nat) (children : List (Kind × Fin n))
  deriving DecidableEq

abbrev SortedGraph537 (n : Nat) := Fin n → SortedNode537 n

def SortedNode537.kind : SortedNode537 n → Kind
  | .unresolved kind => kind
  | .ground c => c.kind
  | .nominal .. => .value

def SortedNode537.node : SortedNode537 n → Node n
  | .unresolved _ => .unresolved
  | .ground c => .scalar (groundColorCode537 c)
  | .nominal key children => .nominal key (children.map Prod.snd)

def sortedToGraph537 (g : SortedGraph537 n) : Graph n := fun j => (g j).node

def completeSortedNode537 (g : SortedGraph537 n) : SortedNode537 n → Prop
  | .unresolved _ => False
  | .ground _ => True
  | .nominal _ children => ∀ e ∈ children, (g e.2).kind = e.1

def ExactSortedClosure537 (g : SortedGraph537 n) : Prop :=
  ∀ i, completeSortedNode537 g (g i)

def checkSortedNode537 (g : SortedGraph537 n) : SortedNode537 n → Bool
  | .unresolved _ => false
  | .ground _ => true
  | .nominal _ children => children.all (fun e => decide ((g e.2).kind = e.1))

def checkSortedClosure537 (g : SortedGraph537 n) : Bool :=
  (List.finRange n).all (fun i => checkSortedNode537 g (g i))

theorem typed_graph_closure_is_exactly_total_and_kind_correct537 (g : SortedGraph537 n) :
    checkSortedClosure537 g = true ↔ ExactSortedClosure537 g := by
  have localLaw (c : SortedNode537 n) : checkSortedNode537 g c = true ↔ completeSortedNode537 g c := by
    cases c <;> simp [checkSortedNode537,completeSortedNode537,List.all_eq_true]
  simp [checkSortedClosure537,ExactSortedClosure537,List.all_eq_true,localLaw]

theorem verified_sorted_graph_cannot_default_a_vertex_to_unresolved537
    {g : SortedGraph537 n} (checked : checkSortedClosure537 g = true) (i : Fin n) :
    sortedToGraph537 g i ≠ .unresolved := by
  have exact := (typed_graph_closure_is_exactly_total_and_kind_correct537 g).mp checked i
  cases atNode : g i with
  | unresolved k =>
    rw [atNode] at exact
    exact False.elim exact
  | ground c => simp [sortedToGraph537,atNode,SortedNode537.node]
  | nominal k cs => simp [sortedToGraph537,atNode,SortedNode537.node]

theorem typed_graph_observational_equality_never_identifies_different_channels537
    {g : SortedGraph537 n} (checked : checkSortedClosure537 g = true) {i j : Fin n}
    (h : ObservationallyEqual (sortedToGraph537 g) i j) : (g i).kind = (g j).kind := by
  have hi := (typed_graph_closure_is_exactly_total_and_kind_correct537 g).mp checked i
  have hj := (typed_graph_closure_is_exactly_total_and_kind_correct537 g).mp checked j
  have obs := h 1
  cases s : g i <;> cases l : g j <;>
    simp only [s,l,completeSortedNode537] at hi hj
  all_goals try contradiction
  all_goals dsimp only [SortedNode537.kind]
  all_goals try rfl
  all_goals simp only [observe,sortedToGraph537,s,l,SortedNode537.node] at obs
  · exact congrArg GroundColor537.kind (ground_color_codes_are_injective537 (View.scalar.inj obs))
  · cases obs
  · cases obs

/-- Once exact kinds and closure are given, reuse the existing finite
quotient theorem. It is relative to this supplied typed observation
graph, not a decoder from arbitrary language states. -/
theorem actual_partition_replay_for_verified_typed_graph_reflects_structural_returns537
    {g : SortedGraph537 n} (checked : checkSortedClosure537 g = true) (i : Fin n) :
    ((∃ (k : Nat) (w : Wire n k), replay (sortedToGraph537 g) i w = some true) ↔
      ReturnsUpToEquality (sortedToGraph537 g) i) ∧
    ((∃ (k : Nat) (w : Wire n k), replay (sortedToGraph537 g) i w = some false) ↔
      ¬ ReturnsUpToEquality (sortedToGraph537 g) i) :=
  Yulang.QuotientObservation471.exists_exact_finite_replay
    (verified_sorted_graph_cannot_default_a_vertex_to_unresolved537 checked) i

end Yulang.G21OriginalKind535
