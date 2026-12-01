import Yulang.GeneralDeclarativeI65I74G21PlannedTypedEdges537

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open CommonDeclaredNominalInspection (Kind)
open GeneralDeclarativeI65 (State Request)
open GeneralDeclarativeI65.I72.ObservationAlternatives473 (Positions)

structure NativeSiteWire537 (p : Nat) where
  request : Request
  authored : OriginalKindWire
  tape : List Site
  root : Fin p

inductive NativeNodeWire537 (p n : Nat) where
  | parent (origin : NativeSiteWire537 p) (children : List (EdgeWire537 n))
  | leaf (origin : NativeSiteWire537 p) (arg : Nat) (proof : GroundLeafWire537)

def GroundLeafWire537.exportKey : GroundLeafWire537 → Option TypedLogicalPlace537
  | .inline _ => none
  | .valueRows name .. => some (.value name)
  | .rowUpperEmpty name _ => some (.effectRow name)

def readNativeSiteWire537 (s : State) (pos : Positions p) (u : NativeSiteWire537 p) :=
  readFullNativeObservation537 s u.request u.authored u.tape pos u.root

def ExactNativeSiteWire537 (s : State) (pos : Positions p) (u : NativeSiteWire537 p) :=
  ExactFullNativeObservation537 s u.request u.authored u.tape pos u.root

/-- Verify the existing source of every exported cell. A ground cell
without an exported name can be reused by another supported proof of
the same color; a named edge cannot name it. -/
def readNativeNodeWire537 (s : State) (pos : Positions p) (table : GraphTable537 n) :
    NativeNodeWire537 p n → Option (GraphCell537 n)
  | .parent u wires => do
    let original ← readOriginalKindInput s u.request u.authored
    let observed ← readNativeSiteWire537 s pos u
    let children ← readPlannedEdges537 s table observed.args wires
    pure ⟨some (.value original.input.lower),.nominal observed.frontier.key children⟩
  | .leaf u i cert => do
    let observed ← readNativeSiteWire537 s pos u
    let row ← observed.args[i]?
    if checkGroundLeaf537 s row cert then
      pure ⟨cert.exportKey,.ground cert.color⟩
    else none

def ExactNativeNodeWire537 (s : State) (pos : Positions p) (table : GraphTable537 n) :
    NativeNodeWire537 p n → GraphCell537 n → Prop
  | .parent u wires, cell =>
    ∃ (source : OriginalKindInput s u.request u.authored) (observed : FullNativeObservation537)
      (children : List (Kind × Fin n)),
      readOriginalKindInput s u.request u.authored = some source ∧
      ExactNativeSiteWire537 s pos u observed ∧
      ExactPlannedEdges537 s table observed.args wires children ∧
      cell = ⟨some (.value source.input.lower),.nominal observed.frontier.key children⟩
  | .leaf u ix cert, cell =>
    ∃ (observed : FullNativeObservation537) (row : ObservedOperand537),
      ExactNativeSiteWire537 s pos u observed ∧ observed.args[ix]? = some row ∧
      ExactGroundLeaf537 s row cert ∧ cell = ⟨cert.exportKey,.ground cert.color⟩

theorem native_node_wire_replays_iff_exact_original_parent_or_leaf537
    {s : State} {pos : Positions p} {table : GraphTable537 n} {wire cell} :
    readNativeNodeWire537 s pos table wire = some cell ↔ ExactNativeNodeWire537 s pos table wire cell := by
  cases wire with
  | parent u wires =>
    constructor
    · intro h
      obtain ⟨original,atSource,rest⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨seen,localRead,rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨edges,looked,last⟩ := Option.bind_eq_some_iff.mp rest
      exact ⟨original,seen,edges,atSource,
        full_native_observation_is_exact_without_dropping_any_original_slot537.mp localRead,
        typed_edges_replay_the_complete_ordered_actual_operand_list537.mp looked,
        (Option.some.inj last).symm⟩
    · rintro ⟨original,seen,edges,atSource,localRule,ordered,rfl⟩
      have found := full_native_observation_is_exact_without_dropping_any_original_slot537.mpr localRule
      have labels := typed_edges_replay_the_complete_ordered_actual_operand_list537.mpr ordered
      simp [readNativeNodeWire537,readNativeSiteWire537,atSource,found,labels]
  | leaf u i cert =>
    constructor
    · intro h
      obtain ⟨seen,read,step⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨row,lookup,final⟩ := Option.bind_eq_some_iff.mp step
      split at final
      · rename_i pass
        exact ⟨seen,row,full_native_observation_is_exact_without_dropping_any_original_slot537.mp read,
          lookup,ground_leaf_checker_iff_original_local_syntax_and_atom_ordinals537.mp pass,
          (Option.some.inj final).symm⟩
      · cases final
    · rintro ⟨seen,row,found,get,rule,rfl⟩
      have actual := full_native_observation_is_exact_without_dropping_any_original_slot537.mpr found
      have yes := ground_leaf_checker_iff_original_local_syntax_and_atom_ordinals537.mpr rule
      simp [readNativeNodeWire537,readNativeSiteWire537,actual,get,yes]

end Yulang.G21OriginalKind535
