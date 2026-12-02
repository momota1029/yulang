import Yulang.GeneralDeclarativeI65I74SurfaceOriginalFileLinkBoundary592
import Yulang.GeneralDeclarativeI65I74SurfaceSelectedLinkSupport592
import Yulang.GeneralDeclarativeI65I74SurfaceWrittenReferenceActual589

/-! Full nonvacuity applications. Locale owners and registry ordinals
are distinct, even if a forged target happens to exist in the tape. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1
namespace Lexical592

open SurfaceA1Goal570.Positive S2 S2.S3 S2.S3.Acceptance589

theorem genuine_seed_application_has_all_selected_link_and_byte_evidence :
    ∃ t p st, OriginalPositiveLinkReplay seedFile 10 writtenSeedReport seedCall t p st 5 "ShowPack" ∧
      p.call.item = .writtenEnum 0 "seed" "one" := by
  obtain ⟨c,t,p,st,role,name,replay⟩ :=
    original_positive_file_gate_supplies_the_joint_lexical_replay actual_seed_with_hand_read_reference_is_accepted
  have eq := original_call_at_unique replay.originalCall seed_call
  subst c
  have roleName : (role,name) = (5,"ShowPack") := (List.cons.inj
    (replay.originalMethod.symm.trans (show RootRole seedFile seedCall 5 "ShowPack" from rfl))).1
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj roleName
  have item : WrittenItem seedFile 10 seedCall (.writtenEnum 0 "seed" "one") :=
    ⟨rfl,rfl,rfl,by unfold SourceItem; decide⟩
  exact ⟨t,p,st,replay,Coherence576.actual_item_origin_unique seed_scope
    replay.exactPrefix.exactOccurrence.itemOrigin item⟩

theorem genuine_keep_application_has_all_selected_link_and_byte_evidence :
    ∃ t p st, OriginalPositiveLinkReplay captureFile 10 writtenKeepReport captureCall t p st 7 "Keep" ∧
      p.call.item = .earlierReturn 9 "loop" "n" 0 := by
  obtain ⟨c,t,p,st,role,name,replay⟩ :=
    original_positive_file_gate_supplies_the_joint_lexical_replay actual_keep_with_hand_read_reference_is_accepted
  have eq := original_call_at_unique replay.originalCall capture_call
  subst c
  have roleName : (role,name) = (7,"Keep") := (List.cons.inj
    (replay.originalMethod.symm.trans (show RootRole captureFile captureCall 7 "Keep" from rfl))).1
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj roleName
  let loop : RecBinder := ⟨"loop","n",⟨428,442⟩,"next","loop","n"⟩
  have item : WrittenItem captureFile 10 captureCall (.earlierReturn 9 "loop" "n" 0) :=
    ⟨rfl,rfl,by decide,by unfold SourceItem; decide,loop,rfl,rfl,rfl⟩
  exact ⟨t,p,st,replay,Coherence576.actual_item_origin_unique capture_scope
    replay.exactPrefix.exactOccurrence.itemOrigin item⟩

theorem actual_seed_role_and_binder_targets_are_not_the_selected_leaf_positions :
    ∃ t p st, OriginalPositiveLinkReplay seedFile 10 writtenSeedReport seedCall t p st 5 "ShowPack" ∧
      linksTo t 10 .methodRole = [5] ∧ linksTo t 10 .receiverSource = [0] ∧
      linksTo t 6 .implRole = [5] ∧ linksTo t 6 .whereRole = [2] ∧
      linksTo t 6 .whereBinder = [6] ∧ linksTo t 3 .implRole = [2] ∧
      linksTo t 3 .rigidHead = [0] := by
  obtain ⟨t,p,st,replay,item⟩ := genuine_seed_application_has_all_selected_link_and_byte_evidence
  have selected := replay.selectionUses
  rw [item] at selected
  obtain ⟨root,receiver,impl,_,child⟩ := selected
  change (0 : Nat) = 0 ∧ ∃ ws i n tag,
    ItemOrigin.writtenEnum 0 "seed" "one" = .writtenEnum i n tag ∧
    ws ∈ st.whereSeeds ∧ ws.registryOrdinal = 2 ∧ ws.source = 6 ∧
    ws.clauseSpan = ⟨269,287⟩ ∧ linksTo t 6 .whereRole = [ws.childRoleSource] ∧
    linksTo t 6 .whereBinder = [6] ∧ linksTo t 3 .implRole = [ws.childRoleSource] ∧
    linksTo t 3 .rigidHead = [i] at child
  obtain ⟨_,ws,i,n,tag,ctor,wsMem,ord,_,_,whereRole,whereBinder,childRole,childHead⟩ := child
  have eqI : i = 0 := (ItemOrigin.writtenEnum.inj ctor).1.symm
  subst i
  let known : WhereSeed := ⟨2,6,⟨269,287⟩,2,key 6⟩
  have knownOriginal : OriginalWhereSeed seedFile known :=
    ⟨seedImpl2,⟨⟨269,287⟩,⟨"a","ShowAtom"⟩⟩,rfl,rfl,rfl,
      ⟨"show_atom","a","x",⟨59,85⟩,rfl⟩,rfl,rfl⟩
  have eqWs : ws = known := Shell578.original_one_where_seed_per_registry_ordinal seed_scope
    ((replay.exactStage.exactWhereSeeds ws).mp wsMem) knownOriginal ord
  subst ws
  exact ⟨t,p,st,replay,root,receiver,impl,whereRole,whereBinder,childRole,childHead⟩

end Lexical592
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1
