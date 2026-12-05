import Audit.I136C651LiteralLoad

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I136
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
set_option maxRecDepth 9000
set_option maxHeartbeats 12000000

def auditRoles651 : List RoleMethods := [
  ⟨⟨"Rise",⟨"entry.yu",6,110,114⟩⟩,1,⟨"rise",⟨"entry.yu",6,151,155⟩⟩,true⟩,
  ⟨⟨"Settle",⟨"entry.yu",7,207,213⟩⟩,1,⟨"settle",⟨"entry.yu",7,250,256⟩⟩,true⟩,
  ⟨⟨"Pack",⟨"entry.yu",8,315,319⟩⟩,1,⟨"pack",⟨"entry.yu",8,364,368⟩⟩,false⟩,
  ⟨⟨"Render",⟨"entry.yu",13,703,709⟩⟩,2,⟨"render",⟨"entry.yu",13,727,733⟩⟩,false⟩,
  ⟨⟨"AuditOne",⟨"entry.yu",14,751,759⟩⟩,1,⟨"audit",⟨"entry.yu",14,774,779⟩⟩,false⟩,
  ⟨⟨"AuditPair",⟨"entry.yu",15,797,806⟩⟩,2,⟨"render",⟨"entry.yu",15,824,830⟩⟩,false⟩,
  ⟨⟨"DefaultAudit",⟨"entry.yu",16,848,860⟩⟩,1,⟨"audit",⟨"entry.yu",16,875,880⟩⟩,true⟩,
  ⟨⟨"DefaultPair",⟨"entry.yu",17,932,943⟩⟩,2,⟨"render",⟨"entry.yu",17,961,967⟩⟩,true⟩,
  ⟨⟨"Unrelated",⟨"entry.yu",18,1020,1029⟩⟩,2,⟨"alternate",⟨"entry.yu",18,1047,1056⟩⟩,false⟩]

def auditImpls651 : List ImplMethods := [
  ⟨⟨"Rise",⟨"entry.yu",9,386,390⟩⟩,1,[⟨"rise",⟨"entry.yu",9,430,434⟩⟩]⟩,
  ⟨⟨"Rise",⟨"entry.yu",10,451,455⟩⟩,1,[⟨"rise",⟨"entry.yu",10,495,499⟩⟩]⟩,
  ⟨⟨"Settle",⟨"entry.yu",11,516,522⟩⟩,1,[]⟩,
  ⟨⟨"Pack",⟨"entry.yu",12,535,539⟩⟩,1,[⟨"pack",⟨"entry.yu",12,675,679⟩⟩]⟩,
  ⟨⟨"Render",⟨"winner.yu",0,9,15⟩⟩,2,[⟨"render",⟨"winner.yu",0,47,53⟩⟩]⟩,
  ⟨⟨"AuditOne",⟨"spare.yu",0,8,16⟩⟩,1,[⟨"audit",⟨"spare.yu",0,34,39⟩⟩]⟩,
  ⟨⟨"AuditOne",⟨"spare.yu",1,67,75⟩⟩,1,[⟨"audit",⟨"spare.yu",1,94,99⟩⟩,⟨"wrong",⟨"spare.yu",1,131,136⟩⟩]⟩]

def auditRoster651 : LoadedMethods := ⟨auditRoles651,auditImpls651⟩

private theorem read_role_0_651 :
    roleMethods (auditRoleBlocks651[0]'(by decide)) = some (auditRoles651[0]'(by decide)) := by
  decide +kernel

private theorem read_role_1_651 :
    roleMethods (auditRoleBlocks651[1]'(by decide)) = some (auditRoles651[1]'(by decide)) := by
  decide +kernel

private theorem read_role_2_651 :
    roleMethods (auditRoleBlocks651[2]'(by decide)) = some (auditRoles651[2]'(by decide)) := by
  decide +kernel

private theorem read_role_3_651 :
    roleMethods (auditRoleBlocks651[3]'(by decide)) = some (auditRoles651[3]'(by decide)) := by
  decide +kernel

private theorem read_role_4_651 :
    roleMethods (auditRoleBlocks651[4]'(by decide)) = some (auditRoles651[4]'(by decide)) := by
  decide +kernel

private theorem read_role_5_651 :
    roleMethods (auditRoleBlocks651[5]'(by decide)) = some (auditRoles651[5]'(by decide)) := by
  decide +kernel

private theorem read_role_6_651 :
    roleMethods (auditRoleBlocks651[6]'(by decide)) = some (auditRoles651[6]'(by decide)) := by
  decide +kernel

private theorem read_role_7_651 :
    roleMethods (auditRoleBlocks651[7]'(by decide)) = some (auditRoles651[7]'(by decide)) := by
  decide +kernel

private theorem read_role_8_651 :
    roleMethods (auditRoleBlocks651[8]'(by decide)) = some (auditRoles651[8]'(by decide)) := by
  decide +kernel

private theorem read_impl_0_651 :
    implMethods (auditImplBlocks651[0]'(by decide)) = some (auditImpls651[0]'(by decide)) := by
  decide +kernel

private theorem read_impl_1_651 :
    implMethods (auditImplBlocks651[1]'(by decide)) = some (auditImpls651[1]'(by decide)) := by
  decide +kernel

private theorem read_impl_2_651 :
    implMethods (auditImplBlocks651[2]'(by decide)) = some (auditImpls651[2]'(by decide)) := by
  decide +kernel

-- The inherited scope parser uses a character search whose backend is
-- opaque to direct reduction. The standard membership equality lets cbv
-- construct a kernel-checked receipt for this one declaration.
attribute [local cbv_eval] String.contains_char_eq
set_option cbv.warning false in
private theorem read_impl_3_651 :
    implMethods (auditImplBlocks651[3]'(by decide)) = some (auditImpls651[3]'(by decide)) := by
  cbv

private theorem read_impl_4_651 :
    implMethods (auditImplBlocks651[4]'(by decide)) = some (auditImpls651[4]'(by decide)) := by
  decide +kernel

private theorem read_impl_5_651 :
    implMethods (auditImplBlocks651[5]'(by decide)) = some (auditImpls651[5]'(by decide)) := by
  decide +kernel

private theorem read_impl_6_651 :
    implMethods (auditImplBlocks651[6]'(by decide)) = some (auditImpls651[6]'(by decide)) := by
  decide +kernel

theorem audit_roster_written651 : LoadedMethodsWritten auditPack651 auditRoster651 := by
  constructor
  · rw [audit_role_filter651]
    refine ⟨(role_row_exact _ _).mp read_role_0_651,
      (role_row_exact _ _).mp read_role_1_651,
      (role_row_exact _ _).mp read_role_2_651,
      (role_row_exact _ _).mp read_role_3_651,
      (role_row_exact _ _).mp read_role_4_651,
      (role_row_exact _ _).mp read_role_5_651,
      (role_row_exact _ _).mp read_role_6_651,
      (role_row_exact _ _).mp read_role_7_651,
      (role_row_exact _ _).mp read_role_8_651,True.intro⟩
  · rw [audit_impl_filter651]
    refine ⟨(impl_row_exact _ _).mp read_impl_0_651,
      (impl_row_exact _ _).mp read_impl_1_651,
      (impl_row_exact _ _).mp read_impl_2_651,
      (impl_row_exact _ _).mp read_impl_3_651,
      (impl_row_exact _ _).mp read_impl_4_651,
      (impl_row_exact _ _).mp read_impl_5_651,
      (impl_row_exact _ _).mp read_impl_6_651,True.intro⟩

def auditFault651 : MethodFault :=
  ⟨.unexpected,⟨"AuditOne",⟨"entry.yu",14,751,759⟩⟩,⟨"AuditOne",⟨"spare.yu",1,67,75⟩⟩,
    ⟨"audit",⟨"entry.yu",14,774,779⟩⟩,⟨"wrong",⟨"spare.yu",1,131,136⟩⟩⟩

theorem audit_fault_exact651 : methodFaults auditRoster651 = some [auditFault651] := by
  decide +kernel



end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I136
