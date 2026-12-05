import PureSelected

open C656OrdinaryElection C656OrdinaryReady
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655
open I133

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125Upper643

namespace C657Pure
set_option maxRecDepth 34000
set_option maxHeartbeats 80000000
set_option cbv.maxSteps 19000000
attribute [local cbv_eval] String.contains_char_eq

def purePort : FileSite := ⟨"e.yu",15,549,557⟩

def pureDictionary : GroundDict654 :=
  ⟨candidate,literal,[],makeReceipt actualArgument C656OrdinaryArgument.actualHead,purePort,
    hPort,valueSliceEdges purePort,rosterFlows input⟩

private theorem entry_window_pure {s : FileSite} {t : String} (w : sliceWritten entryFile s t) :
    WindowInOriginal bundle t.toUTF8 s := by
  obtain ⟨path,lo,hi,bytes⟩ := w
  refine ⟨entryFile,?_,lo,hi,bytes⟩
  rw [path]; rfl

private theorem child_window_pure {s : FileSite} {t : String} (w : sliceWritten childFile s t) :
    WindowInOriginal bundle t.toUTF8 s := by
  obtain ⟨path,lo,hi,bytes⟩ := w
  refine ⟨childFile,?_,lo,hi,bytes⟩
  rw [path]; rfl

private theorem literal_pure : LiteralAtWritten bundle method false literal := by
  obtain ⟨r1,r2,_,_,r3,_,child,tail,line,rd,decoded,cut,body,spell⟩ := literal_authored
  refine ⟨r1,r2,?_,?_,r3,?_,child,tail,line,rd,decoded,cut,body,spell⟩
  · exact child_window_pure (C656OrdinaryBytes.child_cut 0 39 40 "v" (by decide) (by decide) (by cbv))
  · exact child_window_pure (C656OrdinaryBytes.child_cut 0 40 45 " y = " (by decide) (by decide) (by cbv))
  · exact child_window_pure (C656OrdinaryBytes.child_cut 0 45 47 "\"\"" (by decide) (by decide) (by cbv))

theorem pure_dictionary_written {p : ScopedTypedWhere654}
    (inputs : p.inputs = whereInp) (d : p.decision = .kept C656OrdinaryArgument.actualHead) :
    GroundDictWritten bundle q p pureDictionary := by
  unfold GroundDictWritten
  rw [inputs]
  have picked : LiteralSelectionWritten bundle root candidate "v" literal := by
    refine ⟨atBlock 8,⟨vRole,2⟩,?_,⟨rfl,rfl,rfl,rfl⟩,
      Or.inl ⟨method,rfl,?_⟩⟩
    · change knownBinaryRole root "V" = _
      rw [knownBinaryRole,role_sites_same]
      exact C656OrdinaryReady.only_binary_role
    · exact literal_pure
  refine ⟨C656OrdinaryArgument.actualHead,root,d,rfl,exact_root_written,picked,True.intro,
    rfl,rfl,?_,rfl,?_,rfl,rfl⟩
  · exact entry_window_pure (entry_cut 15 549 557 "{n: j a}" (by decide) (by decide) (by cbv))
  · exact child_window_pure (C656OrdinaryBytes.child_cut 0 11 20 "({n: 'a})" (by decide) (by decide) (by cbv))

theorem authored_pure_ready657 :
    ∃ p t, TypedElectionWritten bundle q p ∧ p.inputs.source.argument.body.lower = [] ∧
      p.decision = .kept C656OrdinaryArgument.actualHead ∧ ReleaseTokensWritten bundle p.prelude t ∧
      runFinalView655 bundle q =
        some (stagedOrdinaryView656 ⟨⟨.elected p,some (.string pureDictionary)⟩,some t⟩) := by
  obtain ⟨p,typed,i,d⟩ := actual_pure_typed
  let fr : Frontier655 := ⟨root,callBlock,terms⟩
  have pp : PartsWritten655 callBlock.text terms := (parse_parts_exact655 _ _).mp (by cbv)
  have f : FrontierWritten655 bundle q fr := ⟨exact_root_written,call_located,pp⟩
  have o : upperEnvelopeMarker fr.parts.receiver = false := by cbv
  obtain ⟨t,bytes,last⟩ := original_typed_ordinary_lifts656 f o typed
  rw [(ready_dictionary_exact bundle q p (.string pureDictionary)).mpr (pure_dictionary_written i d)] at last
  exact ⟨p,t,typed,by rw [i]; rfl,d,bytes,last⟩

#print axioms pure_dictionary_written
#print axioms authored_pure_ready657
end C657Pure
