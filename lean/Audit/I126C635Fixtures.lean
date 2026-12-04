import Yulang.GeneralDeclarativeI65I74SurfaceA2I126ScopeRefutation635

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open SurfaceA1Goal570 (returned)

set_option maxHeartbeats 3000000
set_option maxRecDepth 9000

def swappedOnly635 : Source2 :=
  {Nested631.file with consumer := {Nested631.file.consumer with
    first := Nested631.file.consumer.second, second := Nested631.file.consumer.first}}

theorem swapped_only_canonical635 :
    CanonicalMulti swappedOnly635.emit.toUTF8 swappedOnly635.consumerRow swappedOnly635 := by
  obtain ⟨_,_,rows,rec,p,c,partition⟩ := Nested631.nested_file_is_canonical
  exact ⟨rfl,rfl,rows,rec,p,by decide,partition⟩

theorem swapped_only_written635 :
    RawAuthored635 swappedOnly635 Nested631.proj Nested631.origin
      Nested631.rightShape Nested631.leftShape := by
  obtain ⟨p,g,re,an,_,_,_,lane,old,wide,decl,_,_⟩ := Nested631.nested_file_has_all_raw_premises
  have args : ArgsActuallyWritten swappedOnly635 :=
    Or.inr ⟨⟨"rose","one",rfl⟩,
      "loop","prepared",⟨rfl,rfl⟩,Or.inr (Or.inr ⟨"n",rfl⟩)⟩
  exact ⟨p,g,re,an,args,.enum _ _ _ Nested631.rose_enum,
    .recordField "n" "loop" "prepared" ⟨rfl,rfl⟩,lane,old,wide,decl⟩

theorem swapped_arg_no_cycle635 :
    ¬ RawCycleAtPosition swappedOnly635 Nested631.rightShape Nested631.leftShape := by
  intro bad
  have ok : inspectResult
      [port swappedOnly635 0 Nested631.rightShape,port swappedOnly635 1 Nested631.leftShape]
      (actualPairTape632 swappedOnly635 (port swappedOnly635 0 Nested631.rightShape)
        (port swappedOnly635 1 Nested631.leftShape)) = none := by decide
  have nd (j : Nat) (d : Impl2) (h : swappedOnly635.rows[j]? = some (.impl d)) :
      (d.heads.flatMap Pat.vars).Nodup := by
    obtain ⟨_,_,_,_,n,_,_⟩ := swapped_only_written635.2.2.2.2.2.2.2.2.2.2 j d h
    exact n
  exact ((election_written_exact635 swappedOnly635 _ _ nd none).mp ok).1 bad

/-- The no-match mutation still inhabits the frozen written-only domain,
and a checked report says no match rather than dropping the source. -/
theorem swapped_arg_gets_no_match635 : ∃ c w,
    c.election = none ∧ w.projectionPhase = none ∧
    AnswerWritten635 swappedOnly635 Nested631.proj Nested631.origin
      Nested631.rightShape Nested631.leftShape c w ∧
    check635 swappedOnly635.emit.toUTF8 swappedOnly635.consumerRow c w = true := by
  obtain ⟨c,w,ans,h⟩ := (written_only_i126_holds635 _ _).1
    swappedOnly635 swapped_only_canonical635 Nested631.proj Nested631.origin _ _ swapped_only_written635
  have no : ElectionWritten635 swappedOnly635 Nested631.rightShape Nested631.leftShape none := by
    have calcNone : inspectResult
        [port swappedOnly635 0 Nested631.rightShape,port swappedOnly635 1 Nested631.leftShape]
        (actualPairTape632 swappedOnly635 (port swappedOnly635 0 Nested631.rightShape)
          (port swappedOnly635 1 Nested631.leftShape)) = none := by decide
    have nd (j : Nat) (d : Impl2) (h : swappedOnly635.rows[j]? = some (.impl d)) :
        (d.heads.flatMap Pat.vars).Nodup := by
      obtain ⟨_,_,_,_,n,_,_⟩ := swapped_only_written635.2.2.2.2.2.2.2.2.2.2 j d h
      exact n
    exact (election_written_exact635 swappedOnly635 _ _ nd none).mp calcNone
  have e : c.election = none := by
    have he := ans.2.2.2.1
    cases hh : c.election with
    | none => rfl
    | some out =>
      rw [hh] at he
      cases out with
      | rejectedK2 => exact False.elim (no.1 he)
      | kept j => exact False.elim (no.2 j he.2.1)
      | ambiguous => obtain ⟨_,i,_,_,m,_⟩ := he; exact False.elim (no.2 i m)
  have np : w.projectionPhase = none := by
    have hh := ans.2.2.2.2.2
    rw [e] at hh
    cases hp : w.projectionPhase <;> simp_all
  exact ⟨c,w,e,np,ans,h⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
