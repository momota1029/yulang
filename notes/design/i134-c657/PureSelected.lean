import PureStatic
import PurePrelude
import OrdinaryReady

open C656OrdinaryElection
open C656ProducePacket
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125Upper643

namespace C657Pure
set_option maxRecDepth 44000
set_option maxHeartbeats 90000000
set_option cbv.maxSteps 19000000
attribute [local cbv_eval] String.contains_char_eq

def whereInp : WhereInput654 := ⟨input,receiver,[candidate]⟩

theorem role_sites_same : entryRoleBlocks root = entryRoleBlocks C656OrdinaryData.root := by
  have pure : pureTail.filter (·.text.startsWith "role ") = [] := by cbv
  have orig : originalTail.filter (·.text.startsWith "role ") = [] := by cbv
  have p : root.core = entryPrefix ++ pureTail := rfl
  have o : C656OrdinaryData.root.core = entryPrefix ++ originalTail := rfl
  simp [entryRoleBlocks,p,o,List.filter_append,pure,orig]

theorem same_rows : readOneWhereCandidate root roleInventory actualArgument childMethods =
    some candidate := C656OrdinaryElection.kept_candidate_read

theorem receiver_read : readReceiverShape root actualArgument.call.receiver = some receiver := by
  change recShape root "j" "a" (.record "n") = _
  simp only [recShape,stub_read,Option.bind_eq_bind,Option.bind_some]
  rfl

theorem pure_where : originalWhereInput bundle q stat = some whereInp := by
  have roles : (entryRoleBlocks root).mapM (fun b => readEntryRole b.text) = some roleInventory := by
    rw [role_sites_same]
    exact role_inventory_read
  have cand : (binaryStaticImpls stat.methods).mapM
      (readOneWhereCandidate root roleInventory input.argument) = some [candidate] := by
    change ([childMethods].mapM (readOneWhereCandidate root roleInventory actualArgument)) = _
    simp [same_rows]
  have sh : readReceiverShape root input.argument.call.receiver = some receiver := receiver_read
  have shape : [candidate].map (·.head) = input.loaded ∧ stat.call = input.argument.call ∧
      stat.callSite = input.argument.callSite := ⟨rfl,rfl,rfl⟩
  simp only [originalWhereInput,Option.bind_eq_bind,exact_root,Option.bind_some,guarded_read,
    roles,cand,shape,sh] <;> rfl

theorem actual_pure_typed :
    ∃ p, TypedElectionWritten bundle q p ∧ p.inputs = whereInp ∧
      p.decision = .kept C656OrdinaryArgument.actualHead := by
  obtain ⟨pre,run,src,_,_,relative⟩ := pure_prelude_and_receiver
  let p : ScopedTypedWhere654 := ⟨stat,whereInp,pre,.kept C656OrdinaryArgument.actualHead⟩
  have agree : WherePreludeAgrees pre whereInp := by
    unfold WherePreludeAgrees
    rw [src]
    exact ⟨rfl,rfl,rfl,relative⟩
  have chosen : WhereElectionWritten whereInp.receiver whereInp.visible
      (.kept C656OrdinaryArgument.actualHead) := selected_written
  exact ⟨p,⟨original_static_sound _ _ _ pure_static,rfl,
    (original_where_input_exact _ _ _ _).mp pure_where,
    (original_prelude_exact _ _ _).mp run,agree,chosen⟩,rfl,rfl⟩

theorem authored_pure_selection657 :
    ∃ p t, TypedElectionWritten bundle q p ∧ p.inputs.source.argument.body.lower = [] ∧
      p.decision = .kept C656OrdinaryArgument.actualHead ∧ ReleaseTokensWritten bundle p.prelude t ∧
      runFinalView655 bundle q = some (stagedOrdinaryView656
        ⟨⟨.elected p,readReadyDictionary bundle q p⟩,some t⟩) := by
  obtain ⟨p,typed,i,d⟩ := actual_pure_typed
  let fr : Frontier655 := ⟨root,callBlock,terms⟩
  have pp : PartsWritten655 callBlock.text terms := (parse_parts_exact655 _ _).mp (by cbv)
  have f : FrontierWritten655 bundle q fr := ⟨exact_root_written,call_located,pp⟩
  have o : upperEnvelopeMarker fr.parts.receiver = false := by cbv
  obtain ⟨t,bytes,last⟩ := original_typed_ordinary_lifts656 f o typed
  exact ⟨p,t,typed,by rw [i]; rfl,d,bytes,last⟩

#print axioms authored_pure_selection657
end C657Pure
