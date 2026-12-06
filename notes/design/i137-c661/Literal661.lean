import Yulang.I137C661Transport
import LiteralPrefix661
import LiteralTokens661
import Reframe661
import Audit.I136C651Literal

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I137661

set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

private abbrev beforeCall : String := I137Prefix661.originalBefore661
private abbrev givenCall : String := I137Terminal661.auditedCallLine661

private theorem entry_decomposition :
    I136.auditEntryText = beforeCall ++ givenCall ++ "\n" := by
  have ex : String.fromUTF8? I136.auditEntry.bytes = some I136.auditEntryText := I136.decode_text651 _
  have framed := raw_joined_blocks ex I136.auditEntry_blocks_written
  have exactBlocks : I136.auditEntryBlocks.map (·.text) = I137Prefix661.oldBodyBlocks661 ++
      ["my released = [grain::sprout].pack ()\nmy answer = ({slot: wind released}).render (cobalt::blue)"] := rfl
  rw [exactBlocks, String.intercalate_append_of_ne_nil (by decide) (by simp),
    String.intercalate_singleton] at framed
  have endLine :
      "my released = [grain::sprout].pack ()\nmy answer = ({slot: wind released}).render (cobalt::blue)" =
        "my released = [grain::sprout].pack ()" ++ "\n" ++ givenCall := by decide +kernel
  unfold beforeCall
  rw [framed,endLine,I137Prefix661.prefix_as_blocks661]
  simp only [String.append_assoc]

private theorem root_source_written : I137Prefix661.RootWritten beforeCall.toList :=
  I137Prefix661.actual_prefix661

private theorem terminal_source_written : I137Terminal661.ByteLineWritten givenCall :=
  I137Terminal661.audited_call_source661

private theorem extract_middle (a b c : ByteArray) :
    (a ++ b ++ c).extract a.size (a.size + b.size) = b := by
  rw [ByteArray.extract_append]
  simp only [ByteArray.size_append,Nat.sub_self]
  rw [show a.size - (a.size + b.size) = 0 by omega,
    ByteArray.extract_same,ByteArray.append_empty]
  exact ByteArray.extract_append_eq_right rfl rfl

private theorem literal_slices :
    SlicesWritten I136.auditFiles651 I136.auditPack651.call beforeCall givenCall := by
  have raw : I136.auditEntry.bytes =
      beforeCall.toByteArray ++ givenCall.toByteArray ++ "\n".toByteArray := by
    unfold I136.auditEntry
    rw [entry_decomposition]
    simp only [String.toUTF8_eq_toByteArray,String.toByteArray_append]
  have lo : 1145 = beforeCall.toByteArray.size := I137Prefix661.actual_prefix_size661.symm
  have len : givenCall.toByteArray.size = 57 := rfl
  have joined : (beforeCall.toByteArray ++ givenCall.toByteArray).size = 1202 := by
    rw [ByteArray.size_append,← lo,len]
  have total : I136.auditEntry.bytes.size = 1203 := by
    rw [raw,ByteArray.size_append,joined]
    rfl
  rw [I136.audit_terminal_exact651]
  refine ⟨I136.auditEntry,rfl,⟨by decide,total.symm,?_⟩,?_,?_⟩
  · change I136.auditEntry.bytes.extract 1202 I136.auditEntry.bytes.size = "\n".toUTF8
    rw [total,raw]
    exact ByteArray.extract_append_eq_right joined.symm (by rw [joined]; rfl)
  · have fstBytes : I136.auditEntry.bytes.extract 0 1145 = beforeCall.toUTF8 := by
      rw [raw,ByteArray.append_assoc]
      exact ByteArray.extract_append_eq_left lo
    change Decodes (I136.auditEntry.bytes.extract 0 1145) beforeCall
    rw [fstBytes]
    exact ⟨I136.decode_text651 _,rfl⟩
  · have sndBytes : I136.auditEntry.bytes.extract 1145 1202 = givenCall.toUTF8 := by
      rw [raw,lo,← joined,ByteArray.size_append]
      exact extract_middle _ _ _
    change Decodes (I136.auditEntry.bytes.extract 1145 1202) givenCall
    rw [sndBytes]
    exact ⟨I136.decode_text651 _,rfl⟩

theorem exact_original_slices661 :
    SlicesWritten I136.auditFiles651 I136.auditPack651.call
      I137Prefix661.originalBefore661 I137Terminal661.auditedCallLine661 :=
  literal_slices

theorem expects_original_source661 :
    AtWritten I136.auditFiles651 I136.auditPack651.call :=
  ⟨beforeCall,givenCall,literal_slices,root_source_written,terminal_source_written⟩

theorem exact_original_diagnostic661 :
    checkPilot661 I136.auditFiles651 I136.auditSite651
      (.staticRejected [I136.auditFault651]) = true := by
  apply (diagnostic_written_iff _ _ _).mpr
  have original := I136.audit_original_static_written651
  have found := I136.audit_fault_exact651
  exact ⟨I136.auditPack651,I136.auditRoster651,original,expects_original_source661,
    List.cons_ne_nil _ _,(ordered_exact _ _).mp found,
    fun d hd => fault_windows_from_roster _ _ d original.2.2.1
      (((faults_sound_complete _ _ found).2 d).mp hd)⟩

#print axioms expects_original_source661
#print axioms exact_original_diagnostic661

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I137661
