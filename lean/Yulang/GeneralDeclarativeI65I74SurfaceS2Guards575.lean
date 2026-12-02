import Yulang.GeneralDeclarativeI65I74SurfaceS2KeepExact575

/-! Controls for the independent S2 predicate. These are duties on
output origins, not an implementation or proof of the whole target. -/

set_option maxRecDepth 14000
set_option maxHeartbeats 10000000

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.Guards575
open SurfaceA1Goal570.Positive Positive575 Seed575 Keep575 MethodRivals573

def rivalCallTyping : CallTyping :=
  ⟨11,actualCall.site,⟨525,527⟩,.unitArg,.strResult,listKey,receiverType 11,itemType 11,
    .writtenEnum 0 "seed" "one",[(5,"ShowPack"),(9,"Spare")],none⟩

theorem the_same_named_rivals_still_have_exact_written_call_typing :
    ExactCallTyping fileWithTwoMethodRoles 11 actualCall rivalCallTyping := by
  refine ⟨rfl,rfl,⟨rfl,rfl,by decide +kernel⟩,rfl,rfl,rfl,rfl,rfl,
    ⟨rfl,rfl,rfl,List.mem_cons_self⟩,rfl,?_,?_⟩
  · intro i n atRole
    change (i,n) ∈ [(5,"ShowPack"),(9,"Spare")] at atRole
    simp only [List.mem_cons,List.not_mem_nil,or_false] at atRole
    rcases atRole with h | h
    · obtain ⟨ei,en⟩ := Prod.mk.inj h
      subst i; subst n
      exact ⟨⟨⟨191,239⟩,.role "ShowPack" "a" "x" "show_pack" ⟨213,239⟩⟩,
        "a","x",⟨213,239⟩,rfl,rfl,rfl,by decide +kernel⟩
    · obtain ⟨ei,en⟩ := Prod.mk.inj h
      subst i; subst n
      exact ⟨⟨⟨410,455⟩,.role "Spare" "a" "x" "show_pack" ⟨429,455⟩⟩,
        "a","x",⟨429,455⟩,rfl,rfl,rfl,by decide +kernel⟩
  · intro i n
    change none = some (i,n) ↔ methodRoles fileWithTwoMethodRoles actualCall = [(i,n)]
    rw [both_written_roles_are_in_scope_before_selection.2.2]
    simp

theorem invented_typed_role_is_refused_before_selection :
    ¬ ExactCallTyping fileWithTwoMethodRoles 11 actualCall
        {rivalCallTyping with rootRole := some (5,"ShowPack")} := by
  intro ok
  have h := (ok.uniqueRootRole 5 "ShowPack").1 rfl
  unfold RootRole at h
  rw [both_written_roles_are_in_scope_before_selection.2.2] at h
  have no : ¬ ([(5,"ShowPack"),(9,"Spare")] : List (Nat × String)) = [(5,"ShowPack")] := by decide
  exact no h

theorem matching_source_still_rejects_a_shifted_unit_span :
    ¬ ExactCallTyping seedFile 10 seedCall {seedCallTyping with unitSpan := ⟨477,479⟩} := by
  intro ok
  have invalid : (⟨477,479⟩ : Span) = ⟨478,480⟩ := ok.unit.1
  exact (by decide : (⟨477,479⟩ : Span) ≠ ⟨478,480⟩) invalid

theorem matching_source_still_rejects_a_shifted_int_receipt :
    ¬ WrittenRec seedFile {loopTyping with annotation := ⟨420,423⟩} := by
  intro ok
  have same := (actual_seed_only_the_written_recursive_annotation _).1 ok
  have invalid : (⟨420,423⟩ : Span) = ⟨421,424⟩ := congrArg RecTyping.annotation same
  exact (by decide : (⟨420,423⟩ : Span) ≠ ⟨421,424⟩) invalid

theorem a_missing_real_return_alias_is_not_exact :
    ¬ ExactPrefix captureFile 10 captureCall (Emit574.emittedTape captureFile 10)
      {keepTypedPrefix with intervals := [(37,36),(36,43)]} := by
  intro ok
  have h : SourceItem captureFile captureCall.item.value (.inr 9) := List.mem_cons_self
  have someRows : (43,36) ∈ ([(37,36),(36,43)] : List (Nat × Nat)) :=
    (the_actual_item_has_two_return_alias_edges ok h).2
  exact (by decide : (43,36) ∉ ([(37,36),(36,43)] : List (Nat × Nat))) someRows

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.Guards575
