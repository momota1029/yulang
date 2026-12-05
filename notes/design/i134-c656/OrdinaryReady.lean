import OrdinaryLiteral
import OrdinaryElection

open C656OrdinaryData C656OrdinaryBytes C656OrdinaryLoader C656OrdinaryArgument
open C656OrdinaryPrelude C656OrdinaryElection
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655
open I133

namespace C656OrdinaryReady
set_option maxRecDepth 24000
set_option maxHeartbeats 80000000
set_option cbv.maxSteps 14000000
attribute [local cbv_eval] String.contains_char_eq

theorem only_binary_role :
    knownBinaryRole root "V" = [(blockAt 8,⟨vRole,2⟩)] := by
  simp only [knownBinaryRole,role_sites,readsAt,List.filterMap_cons,List.filterMap_nil,
    roles0,roles1,roles2,roles3]
  rfl

theorem member : LiteralSelectionWritten bundle root candidate "v" literal := by
  exact ⟨blockAt 8,⟨vRole,2⟩,only_binary_role,⟨rfl,rfl,rfl,rfl⟩,
    Or.inl ⟨method,rfl,literal_authored⟩⟩

def dictionary : GroundDict654 :=
  ⟨candidate,literal,[],makeReceipt actualArgument actualHead,ePort,hPort,
    valueSliceEdges ePort,rosterFlows input⟩

theorem dictionary_authored {p : ScopedTypedWhere654}
    (inputs : p.inputs = wherePacket) (decision : p.decision = .kept actualHead) :
    GroundDictWritten bundle q p dictionary := by
  unfold GroundDictWritten
  rw [inputs]
  refine ⟨actualHead,root,decision,rfl,exact_root_written,member,True.intro,rfl,rfl,?_,rfl,?_,rfl,rfl⟩
  · exact entry_window (entry_cut 15 551 559 "{n: j a}" (by decide) (by decide) (by cbv))
  · exact child_window (child_cut 0 11 20 "({n: 'a})" (by decide) (by decide) (by cbv))

theorem actual_ordinary_ready656 :
    ∃ p t, TypedElectionWritten bundle q p ∧ p.inputs = wherePacket ∧
      p.decision = .kept actualHead ∧ ReleaseTokensWritten bundle p.prelude t ∧
      runFinalView655 bundle q =
        some (stagedOrdinaryView656 ⟨⟨.elected p,some (.string dictionary)⟩,some t⟩) := by
  obtain ⟨p,t,typed,inputs,decision,earlier,read⟩ := actual_typed_final656
  have ready := (ready_dictionary_exact bundle q p (.string dictionary)).mpr
    (dictionary_authored inputs decision)
  rw [ready] at read
  exact ⟨p,t,typed,inputs,decision,earlier,read⟩

#print axioms dictionary_authored
#print axioms actual_ordinary_ready656
end C656OrdinaryReady
