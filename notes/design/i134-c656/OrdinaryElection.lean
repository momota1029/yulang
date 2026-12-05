import OrdinaryPrelude
import OrdinaryStatic
import Yulang.GeneralDeclarativeI65I74SurfaceA2I134OrdinaryStaging656

open C656OrdinaryData C656OrdinaryLoader C656OrdinaryArgument C656OrdinaryNormalized
open C656OrdinaryPrelude C656OrdinaryStatic C656ProducePacket
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655
open I125Upper643

namespace C656OrdinaryElection
set_option maxRecDepth 38000
set_option maxHeartbeats 90000000
set_option cbv.maxSteps 18000000
attribute [local cbv_eval] String.contains_char_eq

def vRole : Role629 := ⟨"V",[],"v","str",none⟩
private def takeRole (d : Decl629) : Role629 :=
  match d with | .role r => r | _ => vRole
def roleInventory : List Role2 := [⟨takeRole d1,1⟩,⟨takeRole d2,1⟩,⟨takeRole d3,1⟩,⟨vRole,2⟩]

def childMethods : I133.ImplMethods := ⟨⟨"V",⟨"h.yu",0,9,10⟩⟩,2,[⟨"v",⟨"h.yu",0,39,40⟩⟩]⟩
def candidate : WhereCandidate654 := ⟨actualHead,[],childMethods⟩
def receiver : Shape := .record "n" (.cycle 13)
def wherePacket : WhereInput654 := ⟨input,receiver,[candidate]⟩

theorem read_static : readOriginalStatic bundle q = some static := by
  have call := (call_block_exact _ _ _).mpr call_located
  simp only [readOriginalStatic,exact_root,Option.bind_eq_bind,Option.bind_some,call,call_decoded,methods_read,
    all_names,ite_true,no_faults,static] <;> rfl

theorem role_sites : entryRoleBlocks root = [blockAt 2,blockAt 3,blockAt 4,blockAt 8] := by
  have h := congrArg (List.map (·.original) : List PackedBlock → List Block) roleInputs
  simpa [staticRoles,entryRoleBlocks,List.map_map,Function.comp_def,roleBlock,PackedBlock.literal] using h

theorem roles0 : readEntryRole (blockAt 2).text = roleInventory[0]? := by cbv
theorem roles1 : readEntryRole (blockAt 3).text = roleInventory[1]? := by cbv
theorem roles2 : readEntryRole (blockAt 4).text = roleInventory[2]? := by cbv
theorem roles3 : readEntryRole (blockAt 8).text = roleInventory[3]? := by cbv

theorem role_inventory_read :
    (entryRoleBlocks root).mapM (fun b => readEntryRole b.text) = some roleInventory := by
  simp only [role_sites,List.mapM_cons,List.mapM_nil,roles0,roles1,roles2,roles3]
  rfl

theorem kept_candidate_read :
    readOneWhereCandidate root roleInventory actualArgument childMethods = some candidate := by
  unfold readOneWhereCandidate
  rw [childInputs]
  cbv

theorem receiver_read : readReceiverShape root actualArgument.call.receiver = some receiver := by
  change recShape root "j" "a" (.record "n") = _
  simp only [recShape,stub_read,Option.bind_eq_bind,Option.bind_some]
  rfl

theorem where_input_written : WhereInputWritten bundle q static wherePacket := by
  have roster := (role_inventory_exact _ _).mp role_inventory_read
  have kept := (one_where_candidate_exact _ _ _ _ _).mp kept_candidate_read
  have sight := (receiver_shape_exact _ _ _).mp receiver_read
  refine ⟨(source_ingress_exact _ _ _).mp guarded_read,rfl,rfl,rfl,root,roleInventory,
    exact_root_written,roster,?_,sight⟩
  exact ⟨kept,True.intro⟩

theorem where_input_read : originalWhereInput bundle q static = some wherePacket :=
  (original_where_input_exact _ _ _ _).mpr where_input_written

theorem selected_written : WhereElectionWritten receiver wherePacket.visible (.kept actualHead) := by
  apply (where_election_exact _ _ _).mp
  change whereElection receiver [(actualHead,[])] = .kept actualHead
  cbv

theorem actual_typed_election656 :
    ∃ p, TypedElectionWritten bundle q p ∧ p.inputs = wherePacket ∧
      p.decision = .kept actualHead := by
  obtain ⟨pre,run,src,_,_,relative⟩ := actual_prelude_and_receiver656
  let p : ScopedTypedWhere654 := ⟨static,wherePacket,pre,.kept actualHead⟩
  have agree : WherePreludeAgrees pre wherePacket := by
    unfold WherePreludeAgrees
    rw [src]
    exact ⟨rfl,rfl,rfl,relative⟩
  exact ⟨p,⟨original_static_sound _ _ _ read_static,rfl,
    where_input_written,
    (original_prelude_exact _ _ _).mp run,agree,selected_written⟩,rfl,rfl⟩

def terms : CallParts655 := ⟨"b","{n: j a}","v","x"⟩
def front : Frontier655 := ⟨root,callBlock,terms⟩

theorem actual_typed_final656 :
    ∃ p t, TypedElectionWritten bundle q p ∧ p.inputs = wherePacket ∧
      p.decision = .kept actualHead ∧ ReleaseTokensWritten bundle p.prelude t ∧
      runFinalView655 bundle q =
        some (stagedOrdinaryView656 ⟨⟨.elected p,readReadyDictionary bundle q p⟩,some t⟩) := by
  obtain ⟨p,typed,inp,dec⟩ := actual_typed_election656
  have parsed := (parse_parts_exact655 _ _).mp (by
    show parseParts655 callBlock.text = some terms
    cbv)
  have writtenFront : FrontierWritten655 bundle q front := ⟨exact_root_written,call_located,parsed⟩
  have mode : upperEnvelopeMarker front.parts.receiver = false := by cbv
  obtain ⟨t,bytes,last⟩ := original_typed_ordinary_lifts656 writtenFront mode typed
  exact ⟨p,t,typed,inp,dec,bytes,last⟩

#print axioms actual_typed_election656
#print axioms actual_typed_final656

end C656OrdinaryElection
