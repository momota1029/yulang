import CycleStatic660
import K2Join659

open C659 C656OrdinaryData C656OrdinaryArgument C656OrdinaryPrelude C656OrdinaryElection
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655
open I125Upper643

namespace C660
set_option maxRecDepth 45000
set_option maxHeartbeats 40000000
set_option cbv.maxSteps 15000000
attribute [local cbv_eval] String.contains_char_eq

theorem unchanged_prelude : runPrelude files q = runPrelude bundle q := by
  have st : readReleaseStub cycleRoot = readReleaseStub root := by
    have shared : readReleaseStub cycleRoot = some stub := stub_read
    exact shared.trans stub_read.symm
  have prefixEq : prefixBeforeRelease cycleRoot = prefixBeforeRelease root := rfl
  have argument : cycleInput.argument = input.argument := rfl
  simp only [runPrelude,Option.bind_eq_bind,entry_read,C656OrdinaryLoader.exact_root,Option.bind_some,
    cycle_guarded,guarded_read,st,prefixEq,argument]

theorem input_read : originalWhereInput files q cycleStatic = some cycleWhere := by
  have roles : (entryRoleBlocks cycleRoot).mapM (fun b => readEntryRole b.text) =
      some roleInventory := role_inventory_read
  have rc : readReceiverShape cycleRoot cycleInput.argument.call.receiver = some receiver := receiver_read
  have cs : binaryStaticImpls cycleStatic.methods = [childMethod] := rfl
  have only : readOneWhereCandidate cycleRoot roleInventory cycleInput.argument childMethod =
      some cycleCandidate := candidate_read
  have csread : (binaryStaticImpls cycleStatic.methods).mapM
      (readOneWhereCandidate cycleRoot roleInventory cycleInput.argument) =
      some [cycleCandidate] := by
    simp only [cs,List.mapM_cons,List.mapM_nil,only] <;> rfl
  have roots : [cycleCandidate].map (·.head) = cycleInput.loaded := rfl
  have call : cycleStatic.call = cycleInput.argument.call := rfl
  have callSite : cycleStatic.callSite = cycleInput.argument.callSite := rfl
  simp only [originalWhereInput,Option.bind_eq_bind,entry_read,cycle_guarded,
    roles,Option.bind_some,csread,roots,call,callSite,and_self,ite_true,rc] <;> rfl

theorem visible_cycle : (actualHead,[whereClause]) ∈ cycleWhere.visible := by
  change (actualHead,[whereClause]) ∈ [(actualHead,[whereClause])]
  exact List.mem_cons_self

theorem election_written :
    WhereElectionWritten cycleWhere.receiver cycleWhere.visible .rejectedK2 :=
  Or.inl ⟨⟨_,visible_cycle,source_cycle_written⟩,rfl⟩

theorem cycle_frontier :
    ∃ f : Frontier655, FrontierWritten655 files q f ∧ upperEnvelopeMarker f.parts.receiver = false := by
  let f : Frontier655 := ⟨cycleRoot,callBlock,C656OrdinaryElection.terms⟩
  have parsed : PartsWritten655 callBlock.text C656OrdinaryElection.terms :=
    (parse_parts_exact655 _ _).mp (by cbv)
  exact ⟨f,⟨entry_written,call_written,parsed⟩,by cbv⟩

/-- Fully original scoped K2 with the receiver read from the unchanged
producer, rather than supplied as an assumption of the application. -/
theorem original_typed_k2 :
    ∃ p, TypedElectionWritten files q p ∧ p.inputs = cycleWhere ∧ p.decision = .rejectedK2 := by
  obtain ⟨pre,run,src,_,_,relative⟩ := actual_prelude_and_receiver656
  let p : ScopedTypedWhere654 := ⟨cycleStatic,cycleWhere,pre,.rejectedK2⟩
  have agree : WherePreludeAgrees pre cycleWhere := by
    unfold WherePreludeAgrees
    rw [src]
    exact ⟨rfl,rfl,rfl,relative⟩
  have prelude : runPrelude files q = some pre := unchanged_prelude.trans run
  exact ⟨p,⟨original_static_sound _ _ _ read_static,rfl,
    (original_where_input_exact _ _ _ _).mp input_read,
    (original_prelude_exact _ _ _).mp prelude,agree,election_written⟩,rfl,rfl⟩

/-- Exact original UTF-8 source application through the joint report.
The receipt belongs to the same authored head whose where input causes
K2, and the pre-existing original release survives without a dictionary. -/
theorem original_joint_k2_certificate660 :
    ∃ p t,
      TypedElectionWritten files q p ∧ p.decision = .rejectedK2 ∧
      ReleaseTokensWritten files p.prelude t ∧
      runJoint files q = some ⟨stagedNoDictionary659 p t,some (makeGraph cycleInput)⟩ ∧
      (actualHead,[whereClause]) ∈ p.inputs.visible ∧
      WhereCycleWritten actualHead p.inputs.receiver [whereClause] ∧
      physicalReceipt actualArgument actualHead ∈ (makeGraph cycleInput).receipts := by
  obtain ⟨p,typed,same,k2⟩ := original_typed_k2
  obtain ⟨f,front,ordinary⟩ := cycle_frontier
  obtain ⟨_,t,bytes,joint⟩ := original_k2_has_prior_release_and_graph659 front ordinary typed k2
  have g : p.inputs.source = cycleInput := congrArg WhereInput654.source same
  rw [g] at joint
  refine ⟨p,t,typed,k2,bytes,joint,?_⟩
  rw [same]
  exact ⟨visible_cycle,source_cycle_written,List.mem_cons_self⟩

#print axioms unchanged_prelude
#print axioms input_read
#print axioms original_typed_k2
#print axioms original_joint_k2_certificate660
end C660
