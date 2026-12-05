import Static658
import FallbackExtensionActual657
import FallbackWithProducer658
import OrdinaryReady

open C658Raw C658 C657Opaque
open C657Fallback (rowHead actualBindings ClosedFallbackHeadWritten ClosedLiteralFallbackWritten657 fallbackHeadVisible exactMember ClosedFallbackMemberWritten657 ClosedImplForHead runExtendedFallback657 extended_fallback_exact657)
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655
open I133 I125Upper643

namespace C658Source
set_option maxRecDepth 36000
set_option maxHeartbeats 75000000
set_option cbv.maxSteps 16000000
attribute [local cbv_eval] String.contains_char_eq

theorem child_original : OriginalWhereWritten childFile C657Fallback.fromChild rowHead [] :=
  child_same.symm ▸ C657Fallback.fallback_literal_head657.1

theorem candidate_original : ClosedFallbackHeadWritten root actualBindings rowHead := by
  have methods : readRowImplMethods childFile C657Fallback.fromChild = some actualBindings := by cbv
  have written := (row_impl_methods_exact _ _ _).mp methods
  refine ⟨childFile,C657Fallback.fromChild,?_,child_original,
    C657Fallback.fallback_literal_head657.2.1⟩
  rw [child_sites]
  exact .keep written .nil

theorem nominal_role : knownBinaryRole root "V" =
    [(atBlock 8,⟨C656OrdinaryElection.vRole,2⟩)] := by
  unfold knownBinaryRole
  rw [role_blocks]
  exact C656OrdinaryReady.only_binary_role

theorem chosen_visible : fallbackHeadVisible root term.parts.method row.nominal rowHead = true := by
  unfold fallbackHeadVisible
  change true && ("A" == "A") &&
    (match knownBinaryRole root "V" with
     | [(_,r)] => r.arity == 2 && r.declaration.method == "v"
     | _ => false) = true
  rw [nominal_role]
  rfl

theorem fallback_authored658 : ClosedLiteralFallbackWritten657 files q (.kept rowHead) := by
  refine ⟨front,staticPacket,receiver,row,[rowHead],[rowHead],front_seen,
    (upper_static_exact655 _ _ _ _).mp static_read,rfl,rfl,by decide,row_written,?_,?_,rfl⟩
  · change Corresponds (ClosedFallbackHeadWritten root) [actualBindings] [rowHead]
    exact ⟨candidate_original,True.intro⟩
  · have listed : [rowHead].filter (fallbackHeadVisible root term.parts.method row.nominal) = [rowHead] :=
      List.filter_cons_of_pos (p := fallbackHeadVisible root term.parts.method row.nominal) chosen_visible
    change OpaqueRoster "w" ([rowHead].filter (fallbackHeadVisible root term.parts.method row.nominal)) [rowHead]
    rw [listed]
    exact .keep _ (.captureField "a") .nil

theorem legacy_absent658 : runFinalView655 files q = none := by
  exact marked_upper_missing_field_no_final657 front_seen (by cbv)
    ((upper_static_exact655 _ _ _ _).mp static_read) rfl rfl (by decide)

private theorem in_child {site : FileSite} {txt : String} (win : sliceWritten childFile site txt) :
    WindowInOriginal files txt.toUTF8 site := by
  obtain ⟨path,lo,hi,w⟩ := win
  refine ⟨childFile,?_,lo,hi,w⟩
  rw [path]; rfl

theorem child_literal : LiteralAtWritten files exactMember.method false exactMember := by
  refine ⟨rfl,rfl,?_,?_,rfl,?_,childFile,"\"\"\n","\"\"",rfl,by cbv,by cbv,by cbv,rfl⟩
  · exact in_child (show sliceWritten childFile ⟨"h.yu",0,39,40⟩ "v" from ⟨rfl,by decide,by decide,by cbv⟩)
  · exact in_child (show sliceWritten childFile ⟨"h.yu",0,40,45⟩ " y = " from ⟨rfl,by decide,by decide,by cbv⟩)
  · exact in_child (show sliceWritten childFile ⟨"h.yu",0,45,47⟩ "\"\"" from ⟨rfl,by decide,by decide,by cbv⟩)

theorem fallback_member658 : ClosedFallbackMemberWritten657 files q exactMember := by
  refine ⟨rowHead,front,staticPacket,actualBindings,fallback_authored658,front_seen,
    (upper_static_exact655 _ _ _ _).mp static_read,?_,?_⟩
  · change ClosedImplForHead root rowHead [actualBindings] [actualBindings]
    exact .keep candidate_original .nil
  · change LiteralSelectionWritten files root ⟨rowHead,[],actualBindings⟩ "v" exactMember
    exact ⟨atBlock 8,⟨C656OrdinaryElection.vRole,2⟩,nominal_role,⟨rfl,rfl,rfl,rfl⟩,
      Or.inl ⟨exactMember.method,rfl,child_literal⟩⟩

theorem fallback_seen658 :
    runExtendedFallback657 files q = some (.literalFallback (.kept rowHead) (some exactMember)) := by
  apply (extended_fallback_exact657 _ _ _).mpr
  refine ⟨?_,fallback_authored658,fallback_member658⟩
  intro v hw
  have old := (final_view_exact655 _ _ _).mpr hw
  rw [legacy_absent658] at old
  contradiction

#print axioms fallback_authored658
#print axioms fallback_member658
#print axioms fallback_seen658
end C658Source
