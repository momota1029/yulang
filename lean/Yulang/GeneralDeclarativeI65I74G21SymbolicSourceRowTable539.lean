import Yulang.GeneralDeclarativeI65I74G21SourceRowCalculator539

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open CommonDeclaredNominalInspection (Kind)
open GeneralDeclarativeI65 (State Model Fits)
open GeneralDeclarativeI65.I72.ObservationAlternatives473 (Positions)
open CommonRoleRegularGraph (Graph Node)

inductive RowAwareLabel539 (n : Nat) where
  | base (tag : Inference.Base)
  | namedRow (name : Nat)
  | nominal (key : Nat) (edges : List (Kind × Fin n))
  deriving DecidableEq

structure RowAwareCell539 (n : Nat) where
  exportKey : Option TypedLogicalPlace537
  label : RowAwareLabel539 n
  deriving DecidableEq

abbrev RowAwareTable539 (n : Nat) := Fin n → RowAwareCell539 n

def RowAwareLabel539.kind : RowAwareLabel539 n → Kind
  | .namedRow _ => .row
  | _ => .value

/-- The old edge checker reads only the declared kind of a named target.
The placeholder below is never a proof that a named row is empty. Use
rowAwareGraph539, not this compatibility projection, to compare rows. -/
def RowAwareLabel539.toShape : RowAwareLabel539 n → SortedNode537 n
  | .base b => .ground (.valueBase b)
  | .namedRow _ => .ground .emptyEffect
  | .nominal key edges => .nominal key edges

def rowAwareShape539 (table : RowAwareTable539 n) : GraphTable537 n :=
  fun i => ⟨(table i).exportKey,(table i).label.toShape⟩

def RowAwareLabel539.rowOf (rows : RowAssignment539) : RowAwareLabel539 n → Common.Row
  | .namedRow name => rows name
  | _ => Common.rowEmpty

def rowAwareGraph539 (table : RowAwareTable539 n) (color : Nat → Nat) : Graph n := fun i =>
  match (table i).label with
  | .base b => .scalar (groundColorCode537 (.valueBase b))
  | .namedRow name => .scalar (8 + color name)
  | .nominal key edges => .nominal key (edges.map Prod.snd)

inductive RowAwareNodeWire539 (p n : Nat) where
  | namedRow (atSource : OriginalRowSite539 p)
  | valueNode (existing : NativeNodeWire537 p n)

def readRowAwareNode539 (s : State) (pos : Positions p) (table : RowAwareTable539 n) :
    RowAwareNodeWire539 p n → Option (RowAwareCell539 n)
  | .namedRow site => do
    let _ ← readOriginalNamedRow539 s pos site
    pure ⟨some (.effectRow site.name),.namedRow site.name⟩
  | .valueNode wire => do
    let node ← readNativeNodeWire537 s pos (rowAwareShape539 table) wire
    match node.label with
    | .ground (.valueBase b) => some ⟨node.exportKey,.base b⟩
    | .nominal key children => some ⟨node.exportKey,.nominal key children⟩
    | _ => none

def checkRowAwareTable539 (s : State) (pos : Positions p) (table : RowAwareTable539 n)
    (wires : Fin n → RowAwareNodeWire539 p n) : Bool :=
  checkSortedClosure537 (fun i => (rowAwareShape539 table i).label) &&
    checkExports537 (rowAwareShape539 table) &&
    (List.finRange n).all (fun i => decide (readRowAwareNode539 s pos table (wires i) = some (table i)))

theorem typed_topology_from_a_row_aware_table_remains_closed_without_asserting_any_row_values539
    {s : State} {pos : Positions p} {table : RowAwareTable539 n} {wires}
    (yes : checkRowAwareTable539 s pos table wires = true) :
    ExactSortedClosure537 (fun i => (rowAwareShape539 table i).label) := by
  have first := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp yes).1).1
  exact (typed_graph_closure_is_exactly_total_and_kind_correct537 _).mp first

theorem each_verified_named_row_vertex_recovers_its_real_source_operand_not_an_empty_stub539
    {s : State} {pos : Positions p} {table : RowAwareTable539 n} {wires}
    (yes : checkRowAwareTable539 s pos table wires = true) {i : Fin n} {name : Nat}
    (node : (table i).label = .namedRow name) :
    (table i).exportKey = some (.effectRow name) ∧
    ∃ site : OriginalRowSite539 p, wires i = .namedRow site ∧ site.name = name ∧
      ∃ op, ExactOriginalNamedRow539 s pos site op := by
  have all := (Bool.and_eq_true_iff.mp yes).2
  have one := of_decide_eq_true (List.all_eq_true.mp all i (List.mem_finRange i))
  change readRowAwareNode539 s pos table (wires i) = some (table i) at one
  cases w : wires i with
  | namedRow site =>
    rw [w] at one
    obtain ⟨op,atSource,same⟩ := Option.bind_eq_some_iff.mp one
    have witness : (⟨some (.effectRow site.name),.namedRow site.name⟩ : RowAwareCell539 n) = table i := Option.some.inj same
    have sameName := RowAwareLabel539.namedRow.inj ((congrArg RowAwareCell539.label witness).trans node)
    exact ⟨(congrArg RowAwareCell539.exportKey witness).symm.trans (by rw [sameName]),
      site,rfl,sameName,op,actual_named_row_is_replayed_at_its_original_source_and_kind539.mp atSource⟩
  | valueNode old =>
    rw [w] at one
    unfold readRowAwareNode539 at one
    obtain ⟨cell,_,finish⟩ := Option.bind_eq_some_iff.mp one
    split at finish <;> try cases finish
    all_goals
      have same := congrArg RowAwareCell539.label (Option.some.inj finish)
      rw [node] at same
      cases same

theorem refined_graph_never_turns_an_uninterpreted_row_into_a_value_code539
    {table : RowAwareTable539 n} {colors : Nat → Nat} {i j : Fin n} {name b}
    (row : (table i).label = .namedRow name) (val : (table j).label = .base b) :
    rowAwareGraph539 table colors i ≠ rowAwareGraph539 table colors j := by
  intro h
  have key := Node.scalar.inj (by simpa only [rowAwareGraph539,row,val] using h)
  cases b <;> simp [groundColorCode537] at key <;> omega

end Yulang.G21OriginalKind535
