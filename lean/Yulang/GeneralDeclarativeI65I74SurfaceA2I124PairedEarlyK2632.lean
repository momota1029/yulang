import Yulang.GeneralDeclarativeI65I74SurfaceA2I124PairedWhereExact632

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi

set_option linter.unusedSimpArgs false
set_option maxRecDepth 6500
set_option maxHeartbeats 1300000

def actualPairTape632 (f : Source2) (x y : InputSite) : List Seat2 :=
  (List.range f.rows.length).filterMap (matchingSeat f [x,y])

private theorem root_ordinary_iff632 (x y : InputSite) :
    rootReturns [x,y] ≠ [] ↔ ∃ n,x.shape = .cycle n ∨ y.shape = .cycle n := by
  cases hx : x.shape <;> cases hy : y.shape <;> simp [rootReturns,hx,hy]

private theorem nonempty_flag632 {α : Type} (l : List α) : (!l.isEmpty) = true ↔ l ≠ [] := by
  cases l <;> simp

private theorem rejected_iff_first_scan632 (xs : List InputSite) (seats : List Seat2) :
    inspectResult xs seats = some .rejectedK2 ↔ rootReturns xs ≠ [] ∨
      ∃ s ∈ seats, positionalReturns s.visits ≠ [] ∨ s.whereReturns ≠ [] := by
  let e := !(rootReturns xs).isEmpty ||
    seats.any (fun s => !(positionalReturns s.visits).isEmpty || !s.whereReturns.isEmpty)
  have test : e = true ↔ rootReturns xs ≠ [] ∨
      ∃ s ∈ seats, positionalReturns s.visits ≠ [] ∨ s.whereReturns ≠ [] := by
    simp only [e,Bool.or_eq_true,List.any_eq_true,nonempty_flag632]
  unfold inspectResult
  change (if e then some Result.rejectedK2 else _) = some Result.rejectedK2 ↔ _
  by_cases h : e = true
  · simp [h,test.mp h]
  · rw [← test]
    simp only [h,ite_false,iff_false]
    cases es : seats.filter (fun s => eligible s.visits) with
    | nil => simp
    | cons s ss => cases ss <;> simp

private theorem tape_in_original632 {f : Source2} {x y : InputSite} {s : Seat2}
    (h : s ∈ actualPairTape632 f x y) :
    ∃ i, i < f.rows.length ∧ matchingSeat f [x,y] i = some s := by
  obtain ⟨i,mi,eq⟩ := List.mem_filterMap.mp h
  exact ⟨i,List.mem_range.mp mi,eq⟩

private theorem tape_from_original632 {f : Source2} {x y : InputSite} {s : Seat2} {i : Nat}
    (hi : i < f.rows.length) (run : matchingSeat f [x,y] i = some s) : s ∈ actualPairTape632 f x y :=
  List.mem_filterMap.mpr ⟨i,List.mem_range.mpr hi,run⟩

private theorem valid_actual_head_number632 {f : Source2} {d : Impl2} {r : Role2} {i ri : Nat}
    (head : MultiHeadWritten f i d ri r) : i < f.rows.length :=
  (List.getElem?_eq_some_iff.mp head.1).choose

/-- The frozen actual early scan reports K2 exactly for the independent
ordinary root, reached same-position head, or a uniquely captured
ordinary where input. The declared two-head fragment excludes repeated
binders; output checks and candidate election are not premises. -/
theorem paired_k2_before_election_exact632 (f : Source2) (x y : InputSite)
    (one : ∀ (i : Nat) (d : Impl2),f.rows[i]? = some (Row2.impl d) → (d.heads.flatMap Pat.vars).Nodup) :
    inspectResult [x,y] (actualPairTape632 f x y) = some .rejectedK2 ↔
      RawCycleAtPosition f x.shape y.shape := by
  rw [rejected_iff_first_scan632,root_ordinary_iff632]
  constructor
  · intro ret
    rcases ret with root | ⟨s,seen,physical | w⟩
    · exact Or.inl root
    · obtain ⟨i,_,run⟩ := tape_in_original632 seen
      exact Or.inr ⟨i,Or.inl ((paired_head_k2_iff f x y i).mp ⟨s,run,physical⟩)⟩
    · obtain ⟨i,_,run⟩ := tape_in_original632 seen
      obtain ⟨d,ri,r,a,b,head,heads,_,_,_,_⟩ := computed_seat_has_written_head run
      have nd : (a.vars ++ b.vars).Nodup := by simpa [heads] using one i d head.1
      exact Or.inr ⟨i,Or.inr ((paired_where_k2_exact632 x y head heads nd).mp ⟨s,run,w⟩)⟩
  · intro h
    rcases h with root | ⟨i,h | h⟩
    · exact Or.inl root
    · obtain ⟨s,run,hit⟩ := (paired_head_k2_iff f x y i).mpr h
      obtain ⟨_,_,_,_,_,hd,_,_,_,_,_⟩ := computed_seat_has_written_head run
      exact Or.inr ⟨s,tape_from_original632 (valid_actual_head_number632 hd) run,Or.inl hit⟩
    · obtain ⟨d,ri,r,a,b,_,_,hd,heads,_,_,_,_⟩ := h.1
      have nd : (a.vars ++ b.vars).Nodup := by simpa [heads] using one i d hd.1
      obtain ⟨s,run,hit⟩ := (paired_where_k2_exact632 x y hd heads nd).mpr h
      exact Or.inr ⟨s,tape_from_original632 (valid_actual_head_number632 hd) run,Or.inr hit⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
