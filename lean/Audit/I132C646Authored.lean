import Yulang.GeneralDeclarativeI65I74SurfaceA2I132Proof646

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open SurfaceA1Goal570 (returned)
open I125Upper643

set_option maxRecDepth 12000
set_option maxHeartbeats 4800000

/-- Authored independently of the file decoder, in the order of the
independent audit's unchanged late-default holder fixture. -/
def lateGuest646 : Role2 := {Nested631.viewer with
  declaration := {Nested631.viewer.declaration with name := "Guest"}}
def lateVisit646 : Impl2 := {Nested631.good with heads := [.var "a",.var "b"]}
def lateRoleFile646 : Source2 :=
  let old := Fixtures.file true
  ⟨((old.decls.take 5 ++ (old.decls.drop 6).take 5).map Row2.legacy) ++
    [.role Nested631.viewer,.role lateGuest646,.impl lateVisit646,.legacy (.role Fixtures.rightRole)],
    old.recursion,old.producer,⟨"finalized",.atom "rose" "one","view",.record "n" "loop" "prepared"⟩⟩

def lateProj646 : ProjectionAt := {Nested631.proj with owner := 9}
def lateOrigin646 : RawProducer :=
  let p := Nested631.origin
  { p with
    root := 9
    roleRow := 5
    left := {p.left with row := 7}
    right := {p.right with row := 8, roleRow := 13} }

def lateRightShape646 : Shape := .record "n" (.cycle (returned lateRoleFile646.recRow))

private theorem late_rows646 {j : Nat} {r : Row2} (h : lateRoleFile646.rows[j]? = some r) :
    j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
    j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 := by
  have n := (List.getElem?_eq_some_iff.mp h).choose
  change j < 14 at n
  omega

private theorem late_impl646 {j : Nat} {d : Impl2}
    (h : lateRoleFile646.rows[j]? = some (.impl d)) : j = 12 ∧ d = lateVisit646 := by
  rcases late_rows646 h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [lateRoleFile646,Fixtures.file] at h ⊢ <;> simp [h]

private theorem late_role646 {j : Nat} {r : Role2}
    (h : lateRoleFile646.rows[j]? = some (.role r)) :
    (j = 10 ∧ r = Nested631.viewer) ∨ (j = 11 ∧ r = lateGuest646) := by
  rcases late_rows646 h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [lateRoleFile646,Fixtures.file] at h ⊢ <;> simp [h]

theorem late_role_canonical646 :
    CanonicalMulti lateRoleFile646.emit.toUTF8 16 lateRoleFile646 := by
  refine ⟨rfl,rfl,by decide,by decide,by decide,by decide,?_⟩
  constructor
  · intro j d h
    obtain ⟨_,rfl⟩ := late_impl646 h
    exact ⟨10,Nested631.viewer,rfl,rfl⟩
  · intro i d h j r hr
    rcases late_role646 hr with ⟨_,rfl⟩|⟨_,rfl⟩ <;>
      rcases late_rows646 h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [lateRoleFile646,Fixtures.file] at h <;>
      simp [← h,Fixtures.stone,Fixtures.leftImpl,Fixtures.rightImpl,Fixtures.pairImpl,Nested631.viewer,lateGuest646]

private theorem late_seed646 : EnumWritten lateRoleFile646.shadow "seed" "one" 0 :=
  (enum_lookup_iff _ _ _ _).mp (by decide)
private theorem late_rose646 : EnumWritten lateRoleFile646.shadow "rose" "one" 2 :=
  (enum_lookup_iff _ _ _ _).mp (by decide)
private theorem late_azure646 : EnumWritten lateRoleFile646.shadow "azure" "one" 3 :=
  (enum_lookup_iff _ _ _ _).mp (by decide)

theorem late_producer_written646 :
    RawProducerWritten lateRoleFile646.shadow lateProj646 lateOrigin646 := by
  let f := lateRoleFile646.shadow
  have root : SoleHead f (.root "make_ready") 9 :=
    (soleHead_iff _ _ _).mpr ((selected_iff _ _ _).mp (by decide))
  have sl : SoleHead f (.child "LeftLabel" "seed") 7 :=
    (soleHead_iff _ _ _).mpr ((selected_iff _ _ _).mp (by decide))
  have sr : SoleHead f (.child "RightLabel" "seed") 8 :=
    (soleHead_iff _ _ _).mpr ((selected_iff _ _ _).mp (by decide))
  have rp : RoleWritten f "PairLabel" 5 (Fixtures.pairRole true) :=
    (role_lookup_iff _ _ _ _).mp (by decide)
  have rl : RoleWritten f "LeftLabel" 4 Fixtures.leftRole :=
    (role_lookup_iff _ _ _ _).mp (by decide)
  have rr : RoleWritten f "RightLabel" 13 Fixtures.rightRole :=
    (role_lookup_iff _ _ _ _).mp (by decide)
  have left : RawLeafWritten f "seed" Fixtures.leftScope lateOrigin646.left :=
    ⟨rfl,sl,rfl,rl,rfl,rfl,rfl,Or.inr ⟨"既定左",rfl⟩,Or.inl ⟨"明示左",rfl⟩⟩
  have right : RawLeafWritten f "seed" Fixtures.rightScope lateOrigin646.right :=
    ⟨rfl,sr,rfl,rr,rfl,rfl,rfl,Or.inr ⟨"既定右",rfl⟩,Or.inr ⟨rfl,"既定右",rfl⟩⟩
  have lt : RawType f Fixtures.leftRole (Fixtures.leftImpl true) "out" "rose" :=
    ⟨⟨0,some "rose",(member_lookup_iff _ _ _ _).mp (by decide),⟨"one",2,late_rose646⟩,Or.inl rfl⟩,
      "one",2,late_rose646⟩
  have rt : RawType f Fixtures.rightRole (Fixtures.rightImpl true) "note" "azure" :=
    ⟨⟨0,some "azure",(member_lookup_iff _ _ _ _).mp (by decide),⟨"one",3,late_azure646⟩,
      Or.inr ⟨rfl,rfl⟩⟩,"one",3,late_azure646⟩
  refine ⟨rfl,late_seed646,root,rfl,rfl,rp,rfl,rfl,rfl,rfl,rfl,rfl,left,right,?_,late_rose646,?_⟩
  · refine ⟨"rose","azure",lt,rt,?_,Or.inl ⟨rfl,rfl⟩,rfl,Or.inl ⟨rfl,rfl⟩⟩
    intro v _ h
    change Rhs.named "azure" = Rhs.outVar v at h
    contradiction
  · let reserve := reserveFromHolder f lateProj646 lateOrigin646.impl 0 Fixtures.leftScope 4
    have rsv : I123.reserve f lateProj646 lateOrigin646.impl = some reserve := by decide
    obtain ⟨k,w,i,h,hk,hi⟩ := reservation_recovers_holder ((reservation_iff _ _ _ _).mp rsv)
    refine Or.inr ⟨rfl,rfl,by decide,rfl,rfl,k,w,i,h,Or.inl ⟨?_,rfl,?_⟩⟩
    · exact hk.symm
    · exact hi.symm

theorem late_role_authored646 : RawAuthored635 lateRoleFile646 lateProj646 lateOrigin646
    (.nominal "rose") lateRightShape646 := by
  have args : ArgsActuallyWritten lateRoleFile646 :=
    Or.inr ⟨⟨"rose","one",rfl⟩,"loop","prepared",⟨rfl,rfl⟩,Or.inr (Or.inr ⟨"n",rfl⟩)⟩
  have wr : I121.WrittenRecUse (recView lateRoleFile646.shadow) := by
    apply (show I121.checkRecUse (recView lateRoleFile646.shadow) = true ↔
      I121.WrittenRecUse (recView lateRoleFile646.shadow) by simp [I121.checkRecUse]).mp
    decide
  refine ⟨(projection_lookup_iff _ _).mp (by decide),late_producer_written646,
    wr,rfl,args,.enum _ _ _ late_rose646,
    .recordField "n" "loop" "prepared" ⟨rfl,rfl⟩,by decide,?_,?_,?_⟩
  · intro j r h
    rcases late_rows646 h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [lateRoleFile646,Fixtures.file] at h <;>
      simp [← h,lateRoleFile646,Fixtures.leftRole,Fixtures.rightRole,Fixtures.pairRole]
  · intro j r h
    rcases late_role646 h with ⟨_,rfl⟩|⟨_,rfl⟩ <;> decide
  · intro j d h
    obtain ⟨rfl,rfl⟩ := late_impl646 h
    have v : MultiRoleWritten lateRoleFile646 "Visit" 10 Nested631.viewer :=
      (multiRole_lookup_iff _ _ _ _).mp (by decide)
    exact ⟨10,Nested631.viewer,⟨rfl,v,rfl,rfl⟩,rfl,by decide,
      ⟨⟨rfl,Or.inl rfl,Or.inl ⟨"選ぶ",rfl⟩⟩,Or.inl ⟨rfl,rfl⟩⟩,
      fun w eq => by simp [lateVisit646,Nested631.good] at eq⟩

def lateRoleSource646 : MethodSource643 :=
  .second lateRoleFile646 lateProj646 lateOrigin646 (.nominal "rose") lateRightShape646

theorem late_role_source_written646 :
    SourceWritten645 lateRoleFile646.emit.toUTF8 16 lateRoleSource646 := by
  refine ⟨⟨late_role_canonical646,?_,late_role_authored646⟩,trivial⟩
  intro label callee binding h
  change WrittenArg.atom "rose" "one" = WrittenArg.record label callee binding at h
  cases h

theorem late_role_both_ways646 :
    ∃ c v, AnswerWritten646 lateRoleFile646.emit.toUTF8 16 lateRoleSource646 c v ∧
      checkKnown646 lateRoleFile646.emit.toUTF8 16 c v = true ∧
      ∃ src, SourceWritten645 lateRoleFile646.emit.toUTF8 16 src ∧
        AnswerWritten646 lateRoleFile646.emit.toUTF8 16 src c v := by
  let result := scoped_known_original_role_holds646 lateRoleFile646.emit.toUTF8 16
  obtain ⟨c,v,ans,ok⟩ := result.1 lateRoleSource646 late_role_source_written646
  exact ⟨c,v,ans,ok,result.2 c v ok⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
