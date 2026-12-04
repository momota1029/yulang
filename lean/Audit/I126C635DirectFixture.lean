import Audit.I126C635Fixtures

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open SurfaceA1Goal570 (returned)

set_option maxRecDepth 12000
set_option maxHeartbeats 3600000
set_option linter.unusedSimpArgs false

def directHead635 : Impl2 :=
  {Nested631.good with heads := [.nominal "rose",.record "n" (.var "a")]}

def directRight635 : Source2 :=
  {Nested631.file with
    rows := Nested631.file.rows.take 12 ++ [.impl directHead635,.impl Nested631.other]
    consumer := ⟨"finalized",.atom "rose" "one","view",.direct "loop" "prepared"⟩}

def directRightShape635 : Shape := .cycle (returned directRight635.recRow)

private theorem direct_rows635 {j : Nat} {r : Row2} (h : directRight635.rows[j]? = some r) :
    j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨
    j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 := by
  have n := (List.getElem?_eq_some_iff.mp h).choose
  change j < 14 at n
  omega

private theorem direct_impl635 {j : Nat} {d : Impl2}
    (h : directRight635.rows[j]? = some (.impl d)) :
    (j = 12 ∧ d = directHead635) ∨ (j = 13 ∧ d = Nested631.other) := by
  rcases direct_rows635 h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [directRight635,Nested631.file,Fixtures.file] at h ⊢ <;> simp [h]

private theorem direct_role635 {j : Nat} {r : Role2}
    (h : directRight635.rows[j]? = some (.role r)) : j = 11 ∧ r = Nested631.viewer := by
  rcases direct_rows635 h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [directRight635,Nested631.file,Fixtures.file] at h ⊢ <;> exact h.symm

private theorem direct_unique_role635 : MultiRoleWritten directRight635 "Visit" 11 Nested631.viewer :=
  (multiRole_lookup_iff _ _ _ _).mp (by decide)

private theorem direct_head635 : MultiHeadWritten directRight635 12 directHead635 11 Nested631.viewer :=
  ⟨rfl,direct_unique_role635,rfl,rfl⟩

theorem direct_right_canonical635 :
    CanonicalMulti directRight635.emit.toUTF8 directRight635.consumerRow directRight635 := by
  refine ⟨rfl,rfl,by decide,by decide,by decide,by decide,?_⟩
  constructor
  · intro j d h
    rcases direct_impl635 h with ⟨_,rfl⟩|⟨_,rfl⟩ <;>
      exact ⟨11,Nested631.viewer,rfl,rfl⟩
  · intro j d h i r hh
    obtain ⟨_,rfl⟩ := direct_role635 hh
    rcases direct_rows635 h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [directRight635,Nested631.file,Fixtures.file] at h <;>
      simp [← h,Fixtures.stone,Fixtures.leftImpl,Fixtures.rightImpl,Fixtures.pairImpl,Nested631.viewer]

theorem direct_right_written635 : RawAuthored635 directRight635 Nested631.proj Nested631.origin
    (.nominal "rose") directRightShape635 := by
  obtain ⟨p,g,re,an,_,_,_,lane,_,_,_,_,_⟩ := Nested631.nested_file_has_all_raw_premises
  have args : ArgsActuallyWritten directRight635 :=
    Or.inr ⟨⟨"rose","one",rfl⟩,"loop","prepared",⟨rfl,rfl⟩,Or.inl rfl⟩
  refine ⟨p,g,re,an,args,.enum _ _ _ Nested631.rose_enum,
    .root "loop" "prepared" ⟨rfl,rfl⟩,lane,?_,?_,?_⟩
  · intro j r h
    rcases direct_rows635 h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [directRight635,Nested631.file,Fixtures.file] at h <;>
      simp [← h,directRight635,Nested631.file,Fixtures.leftRole,Fixtures.rightRole,Fixtures.pairRole]
  · intro j r h
    obtain ⟨_,rfl⟩ := direct_role635 h
    decide
  · intro j d h
    rcases direct_impl635 h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨11,Nested631.viewer,direct_head635,rfl,by decide,
        ⟨⟨rfl,Or.inl rfl,Or.inl ⟨"選ぶ",rfl⟩⟩,Or.inl ⟨rfl,rfl⟩⟩,
        fun w eq => by simp [directHead635,Nested631.good] at eq⟩
    · exact ⟨11,Nested631.viewer,⟨rfl,direct_unique_role635,rfl,rfl⟩,rfl,by decide,
        ⟨⟨rfl,Or.inl rfl,Or.inl ⟨"別",rfl⟩⟩,Or.inl ⟨rfl,rfl⟩⟩,
        fun w eq => by simp [Nested631.other] at eq⟩

theorem direct_right_written_packet635 : ∃ p, AuthPhysical635 directRight635
    (.nominal "rose") directRightShape635 12 p ∧
    (p.slot .actual 0).val = 1 ∧ (p.slot .actual 1).val = 0 := by
  obtain ⟨a,b,h⟩ : ∃ a b, physicalDemands635 directRight635 12 directHead635 = some (a,b) :=
    ⟨_,_,rfl⟩
  let p : PhysicalPair635 := ⟨12,11,port directRight635 0 (.nominal "rose"),
    port directRight635 1 directRightShape635,a,b⟩
  refine ⟨p,⟨directHead635,11,Nested631.viewer,.nominal "rose",.record "n" (.var "a"),
    .captureOrMatch,.reaches [] (returned directRight635.recRow),direct_head635,rfl,
    .nominalEqual "rose",.inspectRecord "n" (.var "a") _,by decide,by decide,a,b,h,rfl⟩,?_,?_⟩
  · rfl
  · rfl

/-- Applied to the genuinely different raw endpoint, not to a synthetic
post-hoc slot permutation. Byte identity is checked by the IO harness. -/
theorem direct_right_bytes_and_physical635 :
    ∃ c w pair, check635 directRight635.emit.toUTF8 directRight635.consumerRow c w = true ∧
      c.election = some .rejectedK2 ∧ recoverPhysical635 directRight635 w 12 = some pair ∧
      (pair.slot .actual 0).val = 1 ∧ (pair.slot .actual 1).val = 0 := by
  obtain ⟨c,w,ann,ok⟩ := (written_only_i126_holds635 _ _).1
    directRight635 direct_right_canonical635 Nested631.proj Nested631.origin _ _ direct_right_written635
  have cyc : RawCycleAtPosition directRight635 (.nominal "rose") directRightShape635 :=
    Or.inl ⟨_,Or.inr rfl⟩
  have he := ann.2.2.2.1
  have k2 : c.election = some .rejectedK2 := by
    cases e : c.election with
    | none => exact False.elim ((e ▸ he).1 cyc)
    | some r =>
      cases r with
      | rejectedK2 => rfl
      | kept k => exact False.elim ((e ▸ he).1 cyc)
      | ambiguous => exact False.elim ((e ▸ he).1 cyc)
  obtain ⟨p,auth,l,r⟩ := direct_right_written_packet635
  exact ⟨c,w,p,ok,k2,(physical_recovery_from_bytes635 ok direct_right_canonical635
    direct_right_written635 12 p).mpr auth,l,r⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
