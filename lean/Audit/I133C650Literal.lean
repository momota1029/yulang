import Yulang.GeneralDeclarativeI65I74SurfaceA2I133Proof650
import Yulang.GeneralDeclarativeI65I74SurfaceA2I133FullInert650

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

/-! Literal kernel replay of original declaration windows. The full
original-file loader is replayed by the runtime audit and is not
evaluated as one giant definitional-equality expression here. -/

private def auditRoleBlock : PackedBlock := ⟨⟨"role Cool 'x:\n    type note = indigo\n    our x.cool: () -> str\n    our x.cool u = \"既定の右\"",⟨"alpha.yu",7,201,297⟩⟩,0,"role Cool 'x:\n    type note = indigo\n    our x.cool: () -> str\n    our x.cool u = \"既定の右\""⟩
private def auditImplBlock : PackedBlock := ⟨⟨"my impl Cool acorn:\n    type note = indigo\n    our x.warm u = \"右の供給 🌙\"",⟨"release.yu",0,0,81⟩⟩,3,"impl Cool acorn:\n    type note = indigo\n    our x.warm u = \"右の供給 🌙\""⟩
private def auditRole : RoleMethods := ⟨⟨"Cool",⟨"alpha.yu",7,206,210⟩⟩,1,⟨"cool",⟨"alpha.yu",7,248,252⟩⟩,true⟩
private def auditImpl : ImplMethods := ⟨⟨"Cool",⟨"release.yu",0,8,12⟩⟩,1,[⟨"warm",⟨"release.yu",0,53,57⟩⟩]⟩
private def auditFault : MethodFault := ⟨.unexpected,⟨"Cool",⟨"alpha.yu",7,206,210⟩⟩,⟨"Cool",⟨"release.yu",0,8,12⟩⟩,⟨"cool",⟨"alpha.yu",7,248,252⟩⟩,⟨"warm",⟨"release.yu",0,53,57⟩⟩⟩
private def auditRows : LoadedMethods := ⟨[auditRole],[auditImpl]⟩
theorem audit_row_receipt650 : RoleRowWritten auditRoleBlock auditRole ∧
    ImplRowWritten auditImplBlock auditImpl ∧ MethodFaultWritten auditRows auditFault := by
  have r : roleMethods auditRoleBlock = some auditRole := by decide +kernel
  have i : implMethods auditImplBlock = some auditImpl := by decide +kernel
  have f : methodFaults auditRows = some [auditFault] := by decide +kernel
  exact ⟨(role_row_exact _ _).mp r,(impl_row_exact _ _).mp i,
    ((faults_sound_complete _ _ f).2 _).mp (by simp)⟩

def actualAuditFiles650 : List OriginalFile := [
  ⟨"alpha.yu","mod left;\n\nmod release;\n\nenum acorn = sprout\n\nenum flint = glint\n\nenum amber = glow\n\nenum indigo = dusk\n\nrole Warm 'x:\n    type out = amber\n    our x.warm: () -> str\n    our x.warm u = \"既定の左\"\n\nrole Cool 'x:\n    type note = indigo\n    our x.cool: () -> str\n    our x.cool u = \"既定の右\"\n\nrole Assemble 'x:\n    type out\n    type witness\n    our x.assemble: () -> out\n\nimpl Warm flint:\n    type out = indigo\n    our x.warm u = \"火打石\"\n\nimpl Warm acorn:\n    type out = amber\n    our x.warm u = \"実の左\"\n\nimpl Cool acorn\n\nimpl Assemble (list 'a):\n    where 'a: Warm(out = 'p)\n    where 'a: Cool(note = indigo)\n    type out = 'p\n    type witness = list 'a::out\n    our x.assemble u = amber::glow\n\nrole Inspect 'x 'y:\n    our x.scan: 'y -> str\n\nrole Examine 'x 'y:\n    our x.scan: 'y -> str\n\nmy coil(v: amber) = {around: coil v}\n\nmy released = [acorn::sprout].assemble ()\nmy result = ({box: coil released}).scan (amber::glow)\n".toUTF8⟩,
  ⟨"left.yu","our impl Inspect ({box: 'a}) amber:\n    our x.scan y = \"監査 λ 🦉\"\n".toUTF8⟩,
  ⟨"release.yu","my impl Cool acorn:\n    type note = indigo\n    our x.warm u = \"右の供給 🌙\"\n".toUTF8⟩]
theorem audit_original_windows650 : FaultWindowsWritten actualAuditFiles650 auditFault := by
  apply (checked_fault_exact _ _).mp
  decide +kernel

private def unaryExtraRoleBlock : PackedBlock := ⟨⟨"role Check 'x:\n    our x.check: () -> str",⟨"alpha.yu",15,804,845⟩⟩,0,"role Check 'x:\n    our x.check: () -> str"⟩
private def unaryExtraImplBlock : PackedBlock := ⟨⟨"pub impl Check acorn:\n    our x.check u = \"正しい 𐐀\"\n    our x.other u = \"余分 🦉\"",⟨"release.yu",0,0,92⟩⟩,4,"impl Check acorn:\n    our x.check u = \"正しい 𐐀\"\n    our x.other u = \"余分 🦉\""⟩
private def unaryExtraRole : RoleMethods := ⟨⟨"Check",⟨"alpha.yu",15,809,814⟩⟩,1,⟨"check",⟨"alpha.yu",15,829,834⟩⟩,false⟩
private def unaryExtraImpl : ImplMethods := ⟨⟨"Check",⟨"release.yu",0,9,14⟩⟩,1,[⟨"check",⟨"release.yu",0,32,37⟩⟩,⟨"other",⟨"release.yu",0,69,74⟩⟩]⟩
private def unaryExtraFault : MethodFault := ⟨.unexpected,⟨"Check",⟨"alpha.yu",15,809,814⟩⟩,⟨"Check",⟨"release.yu",0,9,14⟩⟩,⟨"check",⟨"alpha.yu",15,829,834⟩⟩,⟨"other",⟨"release.yu",0,69,74⟩⟩⟩
private def unaryExtraRows : LoadedMethods := ⟨[unaryExtraRole],[unaryExtraImpl]⟩
theorem unaryExtra_row_receipt650 : RoleRowWritten unaryExtraRoleBlock unaryExtraRole ∧
    ImplRowWritten unaryExtraImplBlock unaryExtraImpl ∧ MethodFaultWritten unaryExtraRows unaryExtraFault := by
  have r : roleMethods unaryExtraRoleBlock = some unaryExtraRole := by decide +kernel
  have i : implMethods unaryExtraImplBlock = some unaryExtraImpl := by decide +kernel
  have f : methodFaults unaryExtraRows = some [unaryExtraFault] := by decide +kernel
  exact ⟨(role_row_exact _ _).mp r,(impl_row_exact _ _).mp i,
    ((faults_sound_complete _ _ f).2 _).mp (by simp)⟩

private def unaryMissingRoleBlock : PackedBlock := ⟨⟨"role Check 'x:\n    our x.check: () -> str",⟨"alpha.yu",15,804,845⟩⟩,0,"role Check 'x:\n    our x.check: () -> str"⟩
private def unaryMissingImplBlock : PackedBlock := ⟨⟨"my impl Check acorn",⟨"release.yu",0,0,19⟩⟩,3,"impl Check acorn"⟩
private def unaryMissingRole : RoleMethods := ⟨⟨"Check",⟨"alpha.yu",15,809,814⟩⟩,1,⟨"check",⟨"alpha.yu",15,829,834⟩⟩,false⟩
private def unaryMissingImpl : ImplMethods := ⟨⟨"Check",⟨"release.yu",0,8,13⟩⟩,1,[]⟩
private def unaryMissingFault : MethodFault := ⟨.missing,⟨"Check",⟨"alpha.yu",15,809,814⟩⟩,⟨"Check",⟨"release.yu",0,8,13⟩⟩,⟨"check",⟨"alpha.yu",15,829,834⟩⟩,⟨"check",⟨"alpha.yu",15,829,834⟩⟩⟩
private def unaryMissingRows : LoadedMethods := ⟨[unaryMissingRole],[unaryMissingImpl]⟩
theorem unaryMissing_row_receipt650 : RoleRowWritten unaryMissingRoleBlock unaryMissingRole ∧
    ImplRowWritten unaryMissingImplBlock unaryMissingImpl ∧ MethodFaultWritten unaryMissingRows unaryMissingFault := by
  have r : roleMethods unaryMissingRoleBlock = some unaryMissingRole := by decide +kernel
  have i : implMethods unaryMissingImplBlock = some unaryMissingImpl := by decide +kernel
  have f : methodFaults unaryMissingRows = some [unaryMissingFault] := by decide +kernel
  exact ⟨(role_row_exact _ _).mp r,(impl_row_exact _ _).mp i,
    ((faults_sound_complete _ _ f).2 _).mp (by simp)⟩

private def binaryExtraRoleBlock : PackedBlock := ⟨⟨"role Examine 'x 'y:\n    our x.scan: 'y -> str",⟨"alpha.yu",14,757,802⟩⟩,0,"role Examine 'x 'y:\n    our x.scan: 'y -> str"⟩
private def binaryExtraImplBlock : PackedBlock := ⟨⟨"my impl Examine flint amber:\n    our x.scan y = \"正しい 𐐀\"\n    our x.other y = \"余分 🦉\"",⟨"release.yu",0,0,98⟩⟩,3,"impl Examine flint amber:\n    our x.scan y = \"正しい 𐐀\"\n    our x.other y = \"余分 🦉\""⟩
private def binaryExtraRole : RoleMethods := ⟨⟨"Examine",⟨"alpha.yu",14,762,769⟩⟩,2,⟨"scan",⟨"alpha.yu",14,787,791⟩⟩,false⟩
private def binaryExtraImpl : ImplMethods := ⟨⟨"Examine",⟨"release.yu",0,8,15⟩⟩,2,[⟨"scan",⟨"release.yu",0,39,43⟩⟩,⟨"other",⟨"release.yu",0,75,80⟩⟩]⟩
private def binaryExtraFault : MethodFault := ⟨.unexpected,⟨"Examine",⟨"alpha.yu",14,762,769⟩⟩,⟨"Examine",⟨"release.yu",0,8,15⟩⟩,⟨"scan",⟨"alpha.yu",14,787,791⟩⟩,⟨"other",⟨"release.yu",0,75,80⟩⟩⟩
private def binaryExtraRows : LoadedMethods := ⟨[binaryExtraRole],[binaryExtraImpl]⟩
theorem binaryExtra_row_receipt650 : RoleRowWritten binaryExtraRoleBlock binaryExtraRole ∧
    ImplRowWritten binaryExtraImplBlock binaryExtraImpl ∧ MethodFaultWritten binaryExtraRows binaryExtraFault := by
  have r : roleMethods binaryExtraRoleBlock = some binaryExtraRole := by decide +kernel
  have i : implMethods binaryExtraImplBlock = some binaryExtraImpl := by decide +kernel
  have f : methodFaults binaryExtraRows = some [binaryExtraFault] := by decide +kernel
  exact ⟨(role_row_exact _ _).mp r,(impl_row_exact _ _).mp i,
    ((faults_sound_complete _ _ f).2 _).mp (by simp)⟩

private def binaryMissingRoleBlock : PackedBlock := ⟨⟨"role Examine 'x 'y:\n    our x.scan: 'y -> str",⟨"alpha.yu",14,757,802⟩⟩,0,"role Examine 'x 'y:\n    our x.scan: 'y -> str"⟩
private def binaryMissingImplBlock : PackedBlock := ⟨⟨"pub impl Examine flint amber",⟨"release.yu",0,0,28⟩⟩,4,"impl Examine flint amber"⟩
private def binaryMissingRole : RoleMethods := ⟨⟨"Examine",⟨"alpha.yu",14,762,769⟩⟩,2,⟨"scan",⟨"alpha.yu",14,787,791⟩⟩,false⟩
private def binaryMissingImpl : ImplMethods := ⟨⟨"Examine",⟨"release.yu",0,9,16⟩⟩,2,[]⟩
private def binaryMissingFault : MethodFault := ⟨.missing,⟨"Examine",⟨"alpha.yu",14,762,769⟩⟩,⟨"Examine",⟨"release.yu",0,9,16⟩⟩,⟨"scan",⟨"alpha.yu",14,787,791⟩⟩,⟨"scan",⟨"alpha.yu",14,787,791⟩⟩⟩
private def binaryMissingRows : LoadedMethods := ⟨[binaryMissingRole],[binaryMissingImpl]⟩
theorem binaryMissing_row_receipt650 : RoleRowWritten binaryMissingRoleBlock binaryMissingRole ∧
    ImplRowWritten binaryMissingImplBlock binaryMissingImpl ∧ MethodFaultWritten binaryMissingRows binaryMissingFault := by
  have r : roleMethods binaryMissingRoleBlock = some binaryMissingRole := by decide +kernel
  have i : implMethods binaryMissingImplBlock = some binaryMissingImpl := by decide +kernel
  have f : methodFaults binaryMissingRows = some [binaryMissingFault] := by decide +kernel
  exact ⟨(role_row_exact _ _).mp r,(impl_row_exact _ _).mp i,
    ((faults_sound_complete _ _ f).2 _).mp (by simp)⟩

def actualAuditSite650 : OriginalOccurrence := ⟨"alpha.yu",17⟩

/-- The remaining lexical-load equality is checked for these very file bytes
by the corresponding IO replay. The new theorem is instantiated at the
fixed original audit bundle and does not take a chosen candidate or wire as input. -/
theorem actual_audit_application650
    (sourceScan : readMethodFaults actualAuditFiles650 actualAuditSite650 = some [auditFault]) :
    ResultWritten650 actualAuditFiles650 actualAuditSite650 (.staticRejected [auditFault]) ∧
      checkPilot650 actualAuditFiles650 actualAuditSite650 (.staticRejected [auditFault]) = true := by
  have checked := (check650_diagnostic_iff _ _ _).mpr ⟨by simp,sourceScan⟩
  exact ⟨(scoped_loaded_method_static_holds650 _ _).2 _ checked,checked⟩

theorem actual_audit_independent_forward650
    (sourceScan : readMethodFaults actualAuditFiles650 actualAuditSite650 = some [auditFault]) :
    ∃ out, ResultWritten650 actualAuditFiles650 actualAuditSite650 out ∧
      checkPilot650 actualAuditFiles650 actualAuditSite650 out = true := by
  obtain ⟨p,s,source,mem⟩ := static_read_reverse _ _ _ sourceScan
  exact ((scoped_loaded_method_static_holds650 _ _).1 p s source).mp
    (Or.inr ⟨auditFault,(mem _).mp (by simp)⟩)

/-- The frozen legacy theorem is not refuted by this specimen: an old
checked result still entails exactly its old written relation. What the
same specimen rules out is the stronger method-conformance assertion. -/
theorem actual_audit_old_boundary650 (out : Pilot648)
    (old : checkPilot648 actualAuditFiles650 actualAuditSite650 out = true)
    (scan : readMethodFaults actualAuditFiles650 actualAuditSite650 = some [auditFault]) :
    (∃ p src r w, EntryProjectionWritten actualAuditFiles650 actualAuditSite650 p ∧
      I125Upper643.SourceWritten645 p.emit.toUTF8 p.blocks.length src ∧
      I125Upper643.AnswerWritten646 p.emit.toUTF8 p.blocks.length src r w ∧
      TracedAnswerWritten actualAuditFiles650 p r w out) ∧
    ¬ (∀ files q result, checkPilot648 files q result = true →
      readMethodFaults files q = some []) := by
  refine ⟨(scoped_known_direct_visibility_holds649 _ _).2 out old,?_⟩
  intro tooStrong
  have bad := tooStrong _ _ out old
  rw [scan] at bad
  cases bad

#print axioms audit_row_receipt650
#print axioms unaryExtra_row_receipt650
#print axioms unaryMissing_row_receipt650
#print axioms binaryExtra_row_receipt650
#print axioms binaryMissing_row_receipt650
#print axioms audit_original_windows650
#print axioms actual_audit_application650
#print axioms actual_audit_independent_forward650
#print axioms actual_audit_old_boundary650

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133


open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133

/-- The replay checks the exact remaining condition of the typed application,
not a reconstruction from a guessed selected declaration. -/
def main (args : List String) : IO Unit := do
  let d := args.headD "../notes/design/i133-c650/fixtures"
  let names := [("audit-entry.yu","alpha.yu"),("left.yu","left.yu"),
    ("invalid-private-unary.yu","release.yu")]
  let fs ← names.mapM fun (name,path) => do
    return (⟨path,← IO.FS.readBinFile (d ++ "/" ++ name)⟩ : OriginalFile)
  unless fs.length == actualAuditFiles650.length &&
      (fs.zip actualAuditFiles650).all (fun (a,b) => a.path == b.path && decide (a.bytes = b.bytes)) do
    throw (IO.userError "literal original audit bundle bytes differ")
  unless readMethodFaults fs actualAuditSite650 == some [auditFault] do
    throw (IO.userError "the original audit bundle did not meet the literal application's premise")
  let some before := runPilot648 fs actualAuditSite650
    | throw (IO.userError "the exact original audit bundle did not reproduce old acceptance")
  unless checkPilot648 fs actualAuditSite650 before do
    throw (IO.userError "the exact old packet did not recheck")
  unless checkPilot650 fs actualAuditSite650 (.staticRejected [auditFault]) do
    throw (IO.userError "the exact original diagnostic did not check")
  IO.println "PASS exact original UTF-8 audit bytes meet the typed application's scan premise"
