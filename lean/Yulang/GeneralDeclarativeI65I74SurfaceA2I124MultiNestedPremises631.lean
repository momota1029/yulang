import Yulang.GeneralDeclarativeI65I74SurfaceA2I124MultiNestedProducer631
import Yulang.GeneralDeclarativeI65I74SurfaceA2I124MultiLocalGap631

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.Nested631

open SurfaceA1Goal570 (returned)
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8000
set_option maxHeartbeats 2200000

def leftShape : Shape := .record "n" (.cycle (returned file.recRow))
def rightShape : Shape := .nominal "rose"

private theorem row_cases {j : Nat} {r : Row2} (h : file.rows[j]? = some r) :
    j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨
    j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 := by
  have bj := (List.getElem?_eq_some_iff.mp h).choose
  change j < 14 at bj
  omega

private theorem actual_impls {j : Nat} {d : Impl2} (h : file.rows[j]? = some (Row2.impl d)) :
    (j = 12 ∧ d = good) ∨ (j = 13 ∧ d = other) := by
  rcases row_cases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [file,Fixtures.file] at h ⊢ <;> simp [h]

private theorem actual_roles {j : Nat} {r : Role2} (h : file.rows[j]? = some (Row2.role r)) :
    j = 11 ∧ r = viewer := by
  rcases row_cases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [file,Fixtures.file] at h ⊢ <;> exact h.symm

private theorem viewer_written : MultiRoleWritten file "Visit" 11 viewer :=
  (multiRole_lookup_iff file "Visit" 11 viewer).mp (by decide)

private theorem legacy_role_ne {j : Nat} {r : Role629}
    (h : file.rows[j]? = some (Row2.legacy (Decl629.role r))) : r.method ≠ file.consumer.method := by
  rcases row_cases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [file,Fixtures.file] at h <;>
    simp [← h,file,Fixtures.leftRole,Fixtures.rightRole,Fixtures.pairRole]

private theorem legacy_impl_ne {j : Nat} {d : Impl629}
    (h : file.rows[j]? = some (Row2.legacy (Decl629.impl d))) : d.role ≠ "Visit" := by
  rcases row_cases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [file,Fixtures.file] at h <;>
    simp [← h,Fixtures.stone,Fixtures.leftImpl,Fixtures.rightImpl,Fixtures.pairImpl]

private theorem written_good : MultiHeadWritten file 12 good 11 viewer :=
  ⟨rfl,viewer_written,rfl,rfl⟩
private theorem written_other : MultiHeadWritten file 13 other 11 viewer :=
  ⟨rfl,viewer_written,rfl,rfl⟩

private theorem good_matches : PairMatch file leftShape rightShape 12 :=
  ⟨good,11,viewer,_,_,.captureOrMatch,.captureOrMatch,written_good,rfl,
    .recordValue "n" (.capture "a" _),.nominalEqual "rose",by decide,by decide⟩

theorem nested_file_is_canonical :
    CanonicalMulti file.emit.toUTF8 file.consumerRow file := by
  refine ⟨rfl,rfl,by decide,by decide,by decide,by decide,?_⟩
  constructor
  · intro j d h
    rcases actual_impls h with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> exact ⟨11,viewer,rfl,rfl⟩
  · intro j d h p r hr
    obtain ⟨_,rfl⟩ := actual_roles hr
    exact fun e => legacy_impl_ne h e.symm

theorem nested_file_has_all_raw_premises :
    RawMulti file proj origin leftShape rightShape := by
  have wr : I121.WrittenRecUse (recView file.shadow) := by
    apply (show I121.checkRecUse (recView file.shadow) = true ↔ I121.WrittenRecUse (recView file.shadow) by simp [I121.checkRecUse]).mp
    decide
  have args : ArgsActuallyWritten file :=
    Or.inl ⟨⟨"loop","prepared",⟨rfl,rfl⟩,Or.inr (Or.inr ⟨"n",rfl⟩)⟩,"rose","one",rfl⟩
  refine ⟨written_projection,nested_original_ground_written,wr,rfl,args,
    .recordField "n" "loop" "prepared" ⟨rfl,rfl⟩,.enum _ _ _ rose_enum,
    by decide,fun j r h => legacy_role_ne h,?_,?_,
    Or.inl ⟨12,good_matches⟩,Or.inl ⟨rfl,?_⟩⟩
  · intro j r hr
    obtain ⟨_,rfl⟩ := actual_roles hr
    decide
  · intro j d h
    rcases actual_impls h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨11,viewer,written_good,rfl,by decide,
        ⟨⟨rfl,Or.inl rfl,Or.inl ⟨"選ぶ",rfl⟩⟩,Or.inl ⟨rfl,rfl⟩⟩,
        fun w e => by simp [good] at e⟩
    · exact ⟨11,viewer,written_other,rfl,by decide,
        ⟨⟨rfl,Or.inl rfl,Or.inl ⟨"別",rfl⟩⟩,Or.inl ⟨rfl,rfl⟩⟩,
        fun w e => by simp [other] at e⟩
  · intro j d _ h
    rcases actual_impls h with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> rfl

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.Nested631
