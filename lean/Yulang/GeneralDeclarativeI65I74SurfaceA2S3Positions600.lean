import Yulang.GeneralDeclarativeI65I74SurfaceA2S3Goal600

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S3
open SurfaceA2Goal594
open SurfaceA1Goal570 (Span Located)

private def prefixEntries (f : File) (n : Nat) : List Entry :=
  (List.range n).filterMap (I116.authoredEntryAt f)

private theorem prefix_step (f : File) (n : Nat) :
    prefixEntries f (n+1) = prefixEntries f n ++ (I116.authoredEntryAt f n).toList := by
  rw [prefixEntries,List.range_succ,List.filterMap_append]
  cases h : I116.authoredEntryAt f n <;> simp [h,prefixEntries]

theorem written_impl_entry_at {f : File} {i : Nat} {s : Span} {d : Impl}
    (h : f.rows[i]? = some (⟨s,.impl d⟩ : Located Stmt)) :
    I116.authoredEntryAt f i = some ⟨I116.priorImplCount f i,i,s,d⟩ := by
  simp [I116.authoredEntryAt,h]

theorem exact_impl_entry_has_written_source {f : File} {i : Nat} {a : Entry}
    (h : I116.authoredEntryAt f i = some a) :
    f.rows[i]? = some ⟨a.span,.impl a.declaration⟩ ∧ a.source = i ∧
      a.ordinal = I116.priorImplCount f i := by
  cases loc : f.rows[i]? with
  | none => simp [I116.authoredEntryAt,loc] at h
  | some row =>
    cases row with
    | mk s st =>
      cases st with
      | impl d =>
        have eq := Option.some.inj ((written_impl_entry_at loc).symm.trans h)
        subst a
        exact ⟨rfl,rfl,rfl⟩
      | role | enum | recursive | call => simp [I116.authoredEntryAt,loc] at h

private theorem rank_step (f : File) (n : Nat) :
    I116.priorImplCount f (n+1) =
      I116.priorImplCount f n + (I116.authoredEntryAt f n).toList.length := by
  unfold I116.priorImplCount
  rw [List.take_add_one,List.filter_append,List.length_append]
  congr 1
  cases loc : f.rows[n]? with
  | none => simp [I116.authoredEntryAt,loc]
  | some row =>
    cases r : row.value <;> simp [I116.authoredEntryAt,loc,r]

private theorem prefix_size (f : File) (n : Nat) :
    (prefixEntries f n).length = I116.priorImplCount f n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [prefix_step,List.length_append,ih,rank_step]

theorem written_impls_have_no_slack_entries (f : File) :
    (I116.authoredEntries f).length = I116.priorImplCount f f.rows.length :=
  prefix_size f f.rows.length

private theorem exact_entry_at_prefix_rank {f : File} {n i : Nat} {a : Entry}
    (within : i < n) (hit : I116.authoredEntryAt f i = some a) :
    (prefixEntries f n)[I116.priorImplCount f i]? = some a := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [prefix_step,List.getElem?_append]
    by_cases h : i < n
    · have old := ih h
      have b := (List.getElem?_eq_some_iff.mp old).1
      simpa [b] using old
    · have eq : i = n := by omega
      subst i
      simp [prefix_size,hit]

theorem written_impl_is_at_its_preceding_impl_count {f : File}
    {i : Nat} {s : Span} {d : Impl}
    (h : f.rows[i]? = some (⟨s,.impl d⟩ : Located Stmt)) :
    (I116.authoredEntries f)[I116.priorImplCount f i]? =
      some ⟨I116.priorImplCount f i,i,s,d⟩ :=
  exact_entry_at_prefix_rank (List.getElem?_eq_some_iff.mp h).1 (written_impl_entry_at h)

private theorem prefix_lookup_origin {f : File} {n j : Nat} {a : Entry}
    (hit : (prefixEntries f n)[j]? = some a) :
    ∃ i, i < n ∧ I116.authoredEntryAt f i = some a ∧ j = I116.priorImplCount f i := by
  induction n with
  | zero => simp [prefixEntries] at hit
  | succ n ih =>
    rw [prefix_step,List.getElem?_append] at hit
    split at hit
    · obtain ⟨i,small,src,eq⟩ := ih hit
      exact ⟨i,by omega,src,eq⟩
    · rename_i notSmall
      cases h : I116.authoredEntryAt f n with
      | none => simp [h] at hit
      | some entry =>
        rw [h] at hit
        have bnd := (List.getElem?_eq_some_iff.mp hit).1
        simp only [Option.toList_some,List.length_cons,List.length_nil] at bnd
        have ind : j - (prefixEntries f n).length = 0 := by omega
        rw [ind] at hit
        have eq := Option.some.inj hit
        subst entry
        exact ⟨n,by omega,h,by rw [←prefix_size]; omega⟩

theorem typed_input_roster_has_only_real_original_positions {f : File} {j : Nat}
    {a : Entry} (hit : (I116.authoredEntries f)[j]? = some a) :
    f.rows[a.source]? = some ⟨a.span,.impl a.declaration⟩ ∧
      j = I116.priorImplCount f a.source ∧ a.ordinal = j := by
  obtain ⟨i,_,src,idx⟩ := prefix_lookup_origin (n := f.rows.length) hit
  obtain ⟨present,owner,rank⟩ := exact_impl_entry_has_written_source src
  exact ⟨owner.symm ▸ present,owner.symm ▸ idx,rank.trans idx.symm⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S3
