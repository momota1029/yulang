import Yulang.GeneralDeclarativeI65I74SurfaceSourceTypedSnapshotPositive581
import Yulang.GeneralDeclarativeI65I74SurfaceS3NominalWhereComplete580

/-! Two adversarial applications of the *same* frozen boundary: two
written implementations sharing an item, and two lexical method
roles with no unique root. Neither case selects a candidate. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.Snapshot581

theorem two_real_where_parents_both_apply_the_frozen_goal
    (goal : SurfaceSourceTypedSnapshotGoal581) :
    ∃ (look : Classifier) (t : Tape) (p : TypedPrefix) (s : Stage) (xs : List Receipt) (v : EnumRead),
      Emit574.emit twiceWhereFile 11 = some t ∧
      Lower576.lower t = some p ∧ Lower578.lower t = some s ∧
      atStages p s = some xs ∧ firstRival ∈ xs ∧ secondRival ∈ xs ∧
      readEnumOperand p = some v ∧
      TypedWhereLink look twiceWhereFile 11 twiceWhereCall p firstRival v "seed" "one" ∧
      TypedWhereLink look twiceWhereFile 11 twiceWhereCall p secondRival v "seed" "one" ∧
      firstRival.pointSlot = secondRival.pointSlot ∧
      firstRival.parent.registryOrdinal ≠ secondRival.parent.registryOrdinal := by
  obtain ⟨look,_,run⟩ := goal
  obtain ⟨sc,ca⟩ := twice_where_is_a_real_in_scope_input
  obtain ⟨orig1,orig2⟩ := both_original_rivals_satisfy_the_relation
  obtain ⟨t,p,s,xs,v,em,_,lp,_,ls,_,lsr,m1,vr,one⟩ :=
    run twiceWhereFile 11 twiceWhereCall firstRival "seed" "one" sc ca orig1 rfl
  obtain ⟨t',p',s',xs',v',em',_,lp',_,ls',_,lsr',m2,vr',two⟩ :=
    run twiceWhereFile 11 twiceWhereCall secondRival "seed" "one" sc ca orig2 rfl
  have tt : t = t' := Option.some.inj (em.symm.trans em')
  subst t'
  have pp : p = p' := Option.some.inj (lp.symm.trans lp')
  subst p'
  have ss : s = s' := Option.some.inj (ls.symm.trans ls')
  subst s'
  have xx : xs = xs' := Option.some.inj (lsr.symm.trans lsr')
  subst xs'
  have vv : v = v' := Option.some.inj (vr.symm.trans vr')
  subst v'
  exact ⟨look,t,p,s,xs,v,em,lp,ls,lsr,m1,m2,vr,one,two,rfl,by decide⟩

open MethodRivals573 (fileWithTwoMethodRoles actualCall
  both_written_roles_are_in_scope_before_selection)

theorem a_real_method_rival_source_has_a_typed_link_without_a_unique_root
    (goal : SurfaceSourceTypedSnapshotGoal581) :
    ∃ (look : Classifier) (t : Tape) (p : TypedPrefix) (s : Stage) (xs : List Receipt)
      (v : EnumRead) (w : Receipt),
      Emit574.emit fileWithTwoMethodRoles 11 = some t ∧
      Lower576.lower t = some p ∧ Lower578.lower t = some s ∧ p.call.rootRole = none ∧
      atStages p s = some xs ∧ w ∈ xs ∧ readEnumOperand p = some v ∧
      TypedWhereLink look fileWithTwoMethodRoles 11 actualCall p w v "seed" "one" := by
  obtain ⟨look,_,run⟩ := goal
  obtain ⟨sc,ca,rivals⟩ := both_written_roles_are_in_scope_before_selection
  let w : Receipt := {seedReceipt with receiverSlot := 46, pointSlot := 47, childPath := [11,0]}
  have iw : Original fileWithTwoMethodRoles 11 actualCall w := by
    obtain ⟨t,xs,em,_,got,char⟩ :=
      Complete580.every_actual_source_has_exact_position_readback fileWithTwoMethodRoles
        11 actualCall sc ca
    have ht : t = Emit574.emittedTape fileWithTwoMethodRoles 11 := Option.some.inj em.symm
    have hx : xs = [w] := by
      rw [ht] at got
      exact Option.some.inj (got.symm.trans method_ambiguity_does_not_erase_the_written_where)
    subst xs
    exact (char w).mp List.mem_cons_self
  obtain ⟨t,p,s,xs,v,em,_,lp,ep,ls,_,stage,mem,readV,typed⟩ :=
    run fileWithTwoMethodRoles 11 actualCall w "seed" "one" sc ca iw rfl
  have noneRoot : p.call.rootRole = none := by
    cases h : p.call.rootRole with
    | none => rfl
    | some pair =>
      obtain ⟨k,n⟩ := pair
      have root := (ep.exactOccurrence.uniqueRootRole k n).mp h
      unfold RootRole at root
      rw [rivals] at root
      cases root
  exact ⟨look,t,p,s,xs,v,w,em,lp,ls,noneRoot,stage,mem,readV,typed⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.Snapshot581
