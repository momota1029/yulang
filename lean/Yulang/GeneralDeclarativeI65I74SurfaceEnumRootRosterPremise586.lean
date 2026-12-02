import Yulang.GeneralDeclarativeI65I74SurfaceEnumRootRosterGoal586
import Yulang.GeneralDeclarativeI65I74SurfaceS3Boundary577
import Yulang.GeneralDeclarativeI65I74SurfaceSolvedRootSeatAlignment585

/-! The original positive seed example and the actual duplicate child
apply every simultaneous caller premise of the frozen next stage. -/
set_option maxRecDepth 22000
set_option maxHeartbeats 18000000
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.Snapshot581
namespace EnumRoster586

open SurfaceA1Goal570.Positive Boundary577
open RecursivePrincipal582.RootRouting584 (registryAddresses registry_role_key_iff_written_role_name)

theorem seed_full_enum_input_and_positive_selection :
    SyntaxScope seedFile ∧ CallAt seedFile 10 seedCall ∧ RootRole seedFile seedCall 5 "ShowPack" ∧
      Emit574.emit seedFile 10 = some (Emit574.emittedTape seedFile 10) ∧
      seedCall.item.value = .variant "seed" "one" ∧ Selects seedFile seedCall seedElection :=
  ⟨seed_scope,seed_call,rfl,rfl,rfl,seed_independent_selection⟩

theorem duplicate_full_enum_input :
    SyntaxScope duplicateFile ∧ CallAt duplicateFile 11 shiftedCall ∧ RootRole duplicateFile shiftedCall 5 "ShowPack" ∧
      Emit574.emit duplicateFile 11 = some (Emit574.emittedTape duplicateFile 11) ∧
      shiftedCall.item.value = .variant "seed" "one" :=
  ⟨duplicate_written_head_is_in_actual_scope.1,duplicate_written_head_is_in_actual_scope.2.1,rfl,rfl,rfl⟩

theorem duplicate_original_child_prevents_a_positive_source_election (sel : Election) :
    ¬ Selects duplicateFile shiftedCall sel := by
  intro h
  unfold Selects at h
  have role : methodRoles duplicateFile shiftedCall = [(5,"ShowPack")] := rfl
  have item : sourceItems duplicateFile shiftedCall.item.value = [.inl 0] := rfl
  rw [role,item] at h
  have impossible : false = true := h.1
  contradiction

theorem seed_child_reference_rows_are_literal_and_ordered :
    writtenChildRows seedFile "ShowAtom" "seed" = [⟨0,3,.matched⟩,⟨1,4,.mismatch⟩] := rfl

theorem duplicate_child_reference_rows_keep_both_equal_heads :
    writtenChildRows duplicateFile "ShowAtom" "seed" = [⟨0,3,.matched⟩,⟨1,4,.mismatch⟩,⟨4,9,.matched⟩] := rfl

theorem exact_enum_roster_keeps_the_actual_child_rows_of_every_original_parent
    {f : File} {q root j src : Nat} {c : Call} {rn name tag : String} {p : TypedPrefix}
    {st : Stage} {v : EnumRead} {rows : List EnumRootRow} {d : Impl} {cl : Located Clause}
    (sc : SyntaxScope f) (rt : RootRole f c root rn) (es : ExactStage f q c p st)
    (ord : rows.map rootAddress = registryAddresses root st)
    (orig : ∀ x ∈ rows, ExactEnumRow f q c root p st v name tag x)
    (written : LookupImpl f j src d) (role : d.roleName = rn) (literal : d.prereq = some cl) :
    ∃ x ∈ rows, ∃ b : ChildRows, x.ordinal = j ∧ x.source = src ∧ x.child = some b ∧
      b.original.parent.clauseSpan = cl.span ∧
      TypedWhereLink sourceClassifier f q c p b.original v name tag ∧
      b.rows = writtenChildRows f cl.value.roleName name := by
  obtain ⟨rg,atRow,atSrc,decl,_,_⟩ := original_ordinal_is_covered es written
  have keyMatch := (registry_role_key_iff_written_role_name sc rt decl).mpr role
  have found : (j,src) ∈ registryAddresses root st := by
    unfold registryAddresses
    exact List.mem_filterMap.mpr
      ⟨(rg,j),List.mem_zipIdx_iff_getElem?.mpr atRow,by simp [keyMatch,atSrc]⟩
  rw [←ord] at found
  obtain ⟨x,hx,atAddress⟩ := List.mem_map.mp found
  have jx : x.ordinal = j := congrArg Prod.fst atAddress
  have ix : x.source = src := congrArg Prod.snd atAddress
  obtain ⟨_,stored,_,loc,_,_,_,_,read⟩ := orig x hx
  rw [jx,ix] at loc
  have originalD : stored = d := (Prod.mk.inj (Option.some.inj (loc.symm.trans written))).1
  subst stored
  rw [literal] at read
  cases child : x.child with
  | none => simp [child] at read
  | some b =>
    rw [child] at read
    exact ⟨x,hx,b,jx,ix,child,read.2.2.2.1,read.2.2.2.2.2.1,read.2.2.2.2.2.2⟩

theorem genuine_seed_positive_applies_the_whole_new_frozen_enum_goal
    (goal : SurfaceEnumRootRosterGoal586) :
    ∃ (route : Tape → Option EnumRouting) (out : EnumRouting) (x : EnumRootRow) (b : ChildRows),
      route (Emit574.emittedTape seedFile 10) = some out ∧ out.elected = some seedElection ∧
      x ∈ out.rows ∧ x.ordinal = 2 ∧ x.source = 6 ∧ x.child = some b ∧ b.original.parent.clauseSpan.startByte = 269 ∧
      b.rows = [⟨0,3,.matched⟩,⟨1,4,.mismatch⟩] := by
  obtain ⟨route,run⟩ := goal
  obtain ⟨sc,ca,rt,em,it,positive⟩ := seed_full_enum_input_and_positive_selection
  obtain ⟨p,st,out,ran,_,_,es,_,_,_,_,_,_,_,order,rows,_,selected⟩ :=
    run _ _ _ _ _ _ _ _ sc ca rt em it
  obtain ⟨x,hx,b,j,i,ch,span,_,roster⟩ :=
    exact_enum_roster_keeps_the_actual_child_rows_of_every_original_parent sc rt es order rows
      (show LookupImpl seedFile 2 6 seedImpl2 from rfl) rfl (show seedImpl2.prereq = some _ from rfl)
  exact ⟨route,out,x,b,ran,(selected _).mpr positive,hx,j,i,ch,congrArg Span.startByte span,
    roster.trans seed_child_reference_rows_are_literal_and_ordered⟩

theorem actual_duplicate_child_applies_the_frozen_goal_but_does_not_select
    (goal : SurfaceEnumRootRosterGoal586) :
    ∃ (route : Tape → Option EnumRouting) (out : EnumRouting) (x : EnumRootRow) (b : ChildRows),
      route (Emit574.emittedTape duplicateFile 11) = some out ∧ out.elected = none ∧
      x ∈ out.rows ∧ x.ordinal = 2 ∧ x.source = 6 ∧ x.child = some b ∧
      b.rows = [⟨0,3,.matched⟩,⟨1,4,.mismatch⟩,⟨4,9,.matched⟩] := by
  obtain ⟨route,run⟩ := goal
  obtain ⟨sc,ca,rt,em,it⟩ := duplicate_full_enum_input
  obtain ⟨p,st,out,ran,_,_,es,_,_,_,_,_,_,_,order,rows,_,selected⟩ :=
    run _ _ _ _ _ _ _ _ sc ca rt em it
  obtain ⟨x,hx,b,j,i,ch,_,_,roster⟩ :=
    exact_enum_roster_keeps_the_actual_child_rows_of_every_original_parent sc rt es order rows
      (show LookupImpl duplicateFile 2 6 seedImpl2 from rfl) rfl (show seedImpl2.prereq = some _ from rfl)
  have none : out.elected = none := by
    cases choose : out.elected with
    | none => rfl
    | some sel => exact False.elim (duplicate_original_child_prevents_a_positive_source_election sel ((selected sel).mp choose))
  exact ⟨route,out,x,b,ran,none,hx,j,i,ch,roster.trans duplicate_child_reference_rows_keep_both_equal_heads⟩

end EnumRoster586
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.Snapshot581
