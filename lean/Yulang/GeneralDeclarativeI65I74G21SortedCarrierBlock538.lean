import Yulang.GeneralDeclarativeI65I74G21ErasureBoundary537

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open CommonDeclaredNominalInspection (Kind)
open CommonNominalFullCarrier (Row Ty observeTy nominal)
open CommonNominalSyntax (State Layer closeBlock blockRef graph)

abbrev SortedBlockLayer538 (n : Nat) := Layer Row (Fin n ⊕ State Row)

def sortedBlockEdge538 : Kind × Fin n → (Fin n ⊕ State Row) ⊕ Row
  | (.value,j) => .inl (.inl j)
  | (.row,_) => .inr Common.rowEmpty

def sortedBlockLayer538 (g : SortedGraph537 n) (i : Fin n) : SortedBlockLayer538 n :=
  match g i with
  | .unresolved _ | .ground .emptyEffect => .bottom
  | .ground (.valueBase b) => .base b
  | .nominal key children => .nominal key (children.map sortedBlockEdge538)

def sortedState538 (g : SortedGraph537 n) (i : Fin n) : State Row :=
  closeBlock (sortedBlockLayer538 g) i

def sortedCarrier538 (g : SortedGraph537 n) (i : Fin n) : Ty :=
  graph Row (sortedState538 g i)

def sortedCarrierEdge538 (g : SortedGraph537 n) : Kind × Fin n → CommonNominalFullCarrier.Argument
  | (.value,j) => .inl (sortedCarrier538 g j)
  | (.row,_) => .inr Common.rowEmpty

theorem role_ground_value_is_compiled_to_its_existing_carrier_base538
    {g : SortedGraph537 n} {i : Fin n} {b : Inference.Base}
    (h : g i = .ground (.valueBase b)) :
    sortedCarrier538 g i = .base b := by
  simp [sortedCarrier538,sortedState538,sortedBlockLayer538,h,Layer.map]

theorem closed_nominal_layer_preserves_value_references_and_effect_arguments538
    {g : SortedGraph537 n} {i : Fin n} {key children}
    (h : g i = .nominal key children) :
    sortedCarrier538 g i = .nominal key
      (children.map fun e => match e with
        | (.value,j) => .inl (sortedState538 g j)
        | (.row,_) => .inr Common.rowEmpty) := by
  simp only [sortedCarrier538,sortedState538,CommonNominalSyntax.graph_closeBlock,
    sortedBlockLayer538,h,Layer.map,List.map_map]
  congr 1
  apply List.map_congr_left
  intro a _
  rcases a with ⟨k,i⟩
  cases k <;> rfl

theorem sort_value_observation_consumes_one_block_constructor538
    (g : SortedGraph537 n) (d : Nat) (i : Fin n) :
    CommonNominalSyntax.observe (graph Row) (d+1) (sortedState538 g i) =
      observeTy d (sortedCarrier538 g i) := rfl

def sortedViewEdge538 (g : SortedGraph537 n) (d : Nat) :
    Kind × Fin n → CommonNominalFullCarrier.FiniteArgument
  | (.value,j) => .inl (CommonNominalSyntax.observe (graph Row) d (sortedState538 g j))
  | (.row,_) => .inr Common.rowEmpty

theorem sorted_nominal_observation_exposes_the_ordered_typed_edges538
    {g : SortedGraph537 n} {i : Fin n} {key children}
    (h : g i = .nominal key children) (d : Nat) :
    observeTy d (sortedCarrier538 g i) = .nominal key (children.map (sortedViewEdge538 g d)) := by
  rw [closed_nominal_layer_preserves_value_references_and_effect_arguments538 h]
  simp only [observeTy,Layer.evalAt,List.map_map]
  congr 1
  apply List.map_congr_left
  intro a _
  rcases a with ⟨k,i⟩
  cases k <;> rfl

theorem a_verified_row_vertex_is_an_empty_effect_ground538
    {g : SortedGraph537 n} (closed : ExactSortedClosure537 g)
    {j : Fin n} (kind : (g j).kind = .row) :
    g j = .ground .emptyEffect := by
  have localClosure := closed j
  cases node : g j with
  | unresolved k =>
    rw [node] at localClosure
    exact False.elim localClosure
  | ground c =>
    cases c
    · simp [node,SortedNode537.kind,GroundColor537.kind] at kind
    · rfl
  | nominal name children =>
    simp [node,SortedNode537.kind] at kind

end Yulang.G21OriginalKind535
