import Yulang.GeneralDeclarativeI65I74G21SymbolicSourceRowTable539
import Yulang.GeneralDeclarativeI65I74G21SourceRowCalculatorFixture539

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open GeneralDeclarativeI65 (Model Fits)
open GeneralDeclarativeI65.I72.ObservationAlternatives473 (Positions)
open CommonDeclaredNominalInspection (Kind)
open CommonNominalFullCarrier (Row Ty observeTy argumentAt Equivalent nominal)
open CommonNominalSyntax (State Layer graph closeBlock)

def RowAwareKinds539 (table : RowAwareTable539 n) : Prop :=
  ∀ i key children, (table i).label = .nominal key children →
    ∀ e ∈ children, (table e.2).label.kind = e.1

theorem authentic_row_aware_topology_preserves_every_child_kind539
    {s : GeneralDeclarativeI65.State} {pos : Positions p} {table : RowAwareTable539 n} {wires}
    (yes : checkRowAwareTable539 s pos table wires = true) :
    RowAwareKinds539 table := by
  intro i key kids node e included
  have h := typed_topology_from_a_row_aware_table_remains_closed_without_asserting_any_row_values539 yes i
  change completeSortedNode537 (fun i => (rowAwareShape539 table i).label) (table i).label.toShape at h
  rw [node] at h
  have kind := h e included
  change (table e.2).label.toShape.kind = e.1 at kind
  cases observed : (table e.2).label <;> simpa [observed,RowAwareLabel539.toShape,RowAwareLabel539.kind,SortedNode537.kind,GroundColor537.kind] using kind

def interpretedRow539 (table : RowAwareTable539 n) (rows : RowAssignment539) (i : Fin n) : Row :=
  (table i).label.rowOf rows

def interpretedBlockEdge539 (table : RowAwareTable539 n) (rows : RowAssignment539) :
    Kind × Fin n → (Fin n ⊕ State Row) ⊕ Row
  | (.value,j) => .inl (.inl j)
  | (.row,j) => .inr (interpretedRow539 table rows j)

def interpretedBlockLayer539 (table : RowAwareTable539 n) (rows : RowAssignment539) (i : Fin n) :
    Layer Row (Fin n ⊕ State Row) :=
  match (table i).label with
  | .base b => .base b
  | .namedRow _ => .bottom
  | .nominal key edges => .nominal key (edges.map (interpretedBlockEdge539 table rows))

def interpretedState539 (table : RowAwareTable539 n) (rows : RowAssignment539) (i : Fin n) : State Row :=
  closeBlock (interpretedBlockLayer539 table rows) i

def interpretedValue539 (table : RowAwareTable539 n) (rows : RowAssignment539) (i : Fin n) : Ty :=
  graph Row (interpretedState539 table rows i)

def interpretedArgument539 (table : RowAwareTable539 n) (rows : RowAssignment539) :
    Kind × Fin n → CommonNominalFullCarrier.Argument
  | (.value,j) => .inl (interpretedValue539 table rows j)
  | (.row,j) => .inr (interpretedRow539 table rows j)

def interpretedViewEdge539 (table : RowAwareTable539 n) (rows : RowAssignment539) (d : Nat) :
    Kind × Fin n → CommonNominalFullCarrier.FiniteArgument
  | (.value,j) => .inl (CommonNominalSyntax.observe (graph Row) d (interpretedState539 table rows j))
  | (.row,j) => .inr (interpretedRow539 table rows j)

theorem interpreted_base_and_row_placeholders_have_distinct_value_layers539
    (table : RowAwareTable539 n) (rows : RowAssignment539) (i : Fin n) :
    ((∀ b, (table i).label = .base b → interpretedValue539 table rows i = .base b)) ∧
    ((∀ x, (table i).label = .namedRow x → interpretedValue539 table rows i = .bottom)) := by
  constructor <;> intro b h <;>
    simp [interpretedValue539,interpretedState539,interpretedBlockLayer539,h,Layer.map]

theorem interpreted_nominal_preserves_the_real_row_payload_at_every_depth539
    {table : RowAwareTable539 n} {rows : RowAssignment539} {i : Fin n} {key edges}
    (label : (table i).label = .nominal key edges) (d : Nat) :
    observeTy d (interpretedValue539 table rows i) =
      .nominal key (edges.map (interpretedViewEdge539 table rows d)) := by
  simp only [observeTy,interpretedValue539,interpretedState539,CommonNominalSyntax.graph_closeBlock,
    interpretedBlockLayer539,label,Layer.map,Layer.evalAt,List.map_map]
  congr 1
  apply List.map_congr_left
  intro e _
  rcases e with ⟨k,j⟩
  cases k <;> rfl

theorem each_finite_interpreted_edge_is_the_carrier_argument_observed_at_that_depth539
    (table : RowAwareTable539 n) (rows : RowAssignment539) (d : Nat) (e : Kind × Fin n) :
    interpretedViewEdge539 table rows d e = argumentAt d (interpretedArgument539 table rows e) := by
  rcases e with ⟨k,j⟩
  cases k
  · cases d <;> rfl
  · rfl

theorem actual_nominal_layer_compares_like_the_full_typed_reference_list539
    {table : RowAwareTable539 n} {rows : RowAssignment539} {i : Fin n} {key edges}
    (label : (table i).label = .nominal key edges) (d : Nat) :
    observeTy d (interpretedValue539 table rows i) = observeTy d
      (nominal key (edges.map (interpretedArgument539 table rows))) := by
  rw [interpreted_nominal_preserves_the_real_row_payload_at_every_depth539 label]
  simp only [CommonNominalFullCarrier.observe_nominal,List.map_map]
  congr 1
  apply List.map_congr_left
  intro e _
  exact each_finite_interpreted_edge_is_the_carrier_argument_observed_at_that_depth539 table rows d e

end Yulang.G21OriginalKind535
