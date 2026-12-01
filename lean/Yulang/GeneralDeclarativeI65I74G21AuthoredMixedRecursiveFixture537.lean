import Yulang.GeneralDeclarativeI65I74G21GroundedSourceFixture537
import Yulang.GeneralDeclarativeI65I74G21OriginalFiniteTypedTable537

set_option maxRecDepth 31000
set_option maxHeartbeats 14000000
namespace Yulang.G21OriginalKind535.Actual.Cyclic537

open GeneralDeclarativeI65 (State Request Origin Model Fits)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeI65.I72.ObservationAlternatives473 (Positions)
open GeneralDeclarativeI65.I72.ObservationRawAlias471 (ClassWire)
open CommonRoleGraphBisimulation (ObservationallyEqual)
open CommonRoleRegularGraph (successors)
open FiniteWorklist (Path)
open Yulang.QuotientObservation471 (ReturnsUpToEquality Wire)

def secondDemand537 : Request := ⟨[744],⟨7,[⟨5,7,6⟩],[]⟩⟩

def secondRawNominal537 : Equation := {sameNumberRaw537 with left := 5}

def recursiveState537 : State :=
  replaceOrdinary536 {sameNumberState537 with origins :=
      [{lo with endpoint := sameNumberLeft537},hi,
        ⟨5,secondDemand537.occurrence,sameNumberLeft537⟩,
        ⟨6,secondDemand537.occurrence,right⟩]}
    ⟨⟨[.rowLe (.var 5) .empty,.rowLe (.var 12) .empty],[]⟩,
     [sameNumberRaw537,secondRawNominal537,rawLeaf]⟩

def exactClass537 (root : Nat) : ClassWire :=
  ⟨[(root,.same)],⟨List.range 20,List.ofFn (fun i : Fin 20 => if i.val = root then 0 else 1)⟩⟩

def positions537 : Positions 2 :=
  ⟨#v[⟨.logical 1,0⟩,⟨.logical 5,1⟩],[],#v[exactClass537 1,exactClass537 5]⟩

def firstSite537 : NativeSiteWire537 2 := ⟨q,ok,Fixture.complete,0⟩
def secondSite537 : NativeSiteWire537 2 :=
  ⟨secondDemand537,{ok with lowerOrigin := 2,upperOrigin := 3},Fixture.complete,1⟩

def authoredChildren537 : List (EdgeWire537 5) :=
  [.rooted 2,.rooted 1,.rooted 3,.ground 4 (.inline .int)]

def mixedGraphTable537 : GraphTable537 5 :=
  fun i =>
    (#v[⟨some (.value 1),.nominal 9 [(.row,2),(.value,1),(.row,3),(.value,4)]⟩,
        ⟨some (.value 5),.nominal 9 [(.row,2),(.value,1),(.row,3),(.value,4)]⟩,
        ⟨some (.effectRow 5),.ground .emptyEffect⟩,
        ⟨some (.effectRow 12),.ground .emptyEffect⟩,
        ⟨none,.ground (.valueBase .int)⟩] : Vector (GraphCell537 5) 5).get i

def mixedNodeWires537 : Fin 5 → NativeNodeWire537 2 5 :=
  fun i =>
    (#v[.parent firstSite537 authoredChildren537,.parent secondSite537 authoredChildren537,
       .leaf firstSite537 0 (.rowUpperEmpty 5 0),.leaf firstSite537 2 (.rowUpperEmpty 12 1),
       .leaf firstSite537 3 (.inline .int)] : Vector (NativeNodeWire537 2 5) 5).get i

theorem authored_mixed_recursive_nodes_are_closed_in_their_same_typed_table537 :
    checkedNativeSourceTable537 recursiveState537 positions537 mixedGraphTable537 mixedNodeWires537 = true := by
  decide +kernel

theorem original_mixed_table_keeps_both_first_grounds_but_only_actual_rigid_visit537 :
    (readNativeSiteWire537 recursiveState537 positions537 firstSite537 |>.map properTypedOperands537) =
      some [(3,.int)] ∧
    (mixedGraphTable537 1).exportKey = some (.value 5) ∧
    (mixedGraphTable537 2).exportKey = some (.effectRow 5) := by
  exact ⟨rfl,rfl,rfl⟩

theorem raw_child_graph_does_not_loop_back_to_the_first_original_parent537 :
    ∀ k : Fin 5, (0 : Fin 5) ∉ successors mixedGraphTable537.graph k := by
  decide +kernel

theorem actual_source_backed_mixed_shape_returns_to_an_equal_observation_not_the_same_vertex537 :
    ReturnsUpToEquality mixedGraphTable537.graph 0 ∧
    (∃ (k : Nat) (w : Wire 5 k),
      replayNativeTable537 recursiveState537 positions537 mixedGraphTable537 mixedNodeWires537 0 w = some true) := by
  have returns : ReturnsUpToEquality mixedGraphTable537.graph 0 := by
    refine ⟨1,by decide +kernel,1,.nil _,?_⟩
    intro depth
    cases depth with
    | zero => rfl
    | succ d => rfl
  have checked := native_table_checker_is_sound_and_complete_for_the_scoped_original_graph537.mp
    authored_mixed_recursive_nodes_are_closed_in_their_same_typed_table537
  exact ⟨returns,(exact_original_table_with_fixed_root_replays_its_scoped_quotient_return537 checked 0).1.mpr returns⟩

def sameNumberForgedWire537 : Fin 5 → NativeNodeWire537 2 5 := fun j =>
  if j = 0 then .parent firstSite537
    [.rooted 1,.rooted 1,.rooted 3,.ground 4 (.inline .int)]
  else mixedNodeWires537 j

def unusedMissingState537 : State := replaceOrdinary536 recursiveState537
  {recursiveState537.current.ordinary with normal := ⟨[.rowLe (.var 5) .empty],[]⟩}

theorem complete_original_graph_rejects_wrong_channel_and_missing_unused_proof537 :
    checkedNativeSourceTable537 recursiveState537 positions537 mixedGraphTable537 sameNumberForgedWire537 = false ∧
    checkedNativeSourceTable537 unusedMissingState537 positions537 mixedGraphTable537 mixedNodeWires537 = false := by
  decide +kernel

end Yulang.G21OriginalKind535.Actual.Cyclic537
