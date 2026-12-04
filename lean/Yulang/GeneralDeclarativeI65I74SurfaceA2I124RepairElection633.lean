import Yulang.GeneralDeclarativeI65I74SurfaceA2I124PairedEarlyK2632

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 900000

theorem seat_tape_row633 {f : Source2} {x y : InputSite} {s : Seat2}
    (h : s ∈ actualPairTape632 f x y) : matchingSeat f [x,y] s.owner = some s := by
  obtain ⟨i,_,hs⟩ := List.mem_filterMap.mp h
  obtain ⟨_,_,_,_,_,_,_,own,_,_,_⟩ := computed_seat_has_written_head hs
  simpa [own] using hs

theorem seat_tape_contains633 {f : Source2} {x y : InputSite} {i : Nat} {s : Seat2}
    (h : matchingSeat f [x,y] i = some s) : s ∈ actualPairTape632 f x y := by
  obtain ⟨_,_,_,_,_,hr,_,_,_,_,_⟩ := computed_seat_has_written_head h
  exact List.mem_filterMap.mpr ⟨i,List.mem_range.mpr (List.getElem?_eq_some_iff.mp hr.1).choose,h⟩

theorem seats_ordered633 (f : Source2) (x y : InputSite) :
    (actualPairTape632 f x y).Pairwise (fun a b => a.owner < b.owner) := by
  unfold actualPairTape632
  apply List.pairwise_lt_range.filterMap
  intro i j ij a ae b be
  obtain ⟨_,_,_,_,_,_,_,ownA,_,_,_⟩ := computed_seat_has_written_head ae
  obtain ⟨_,_,_,_,_,_,_,ownB,_,_,_⟩ := computed_seat_has_written_head be
  simpa [ownA,ownB] using ij

/-- Eligible rows of the actual two-position scan are exactly the
independently written ordinary matches, preserving the declaration row. -/
theorem election_support_exact633 (f : Source2) (x y : InputSite) (i : Nat) :
    (∃ s ∈ (actualPairTape632 f x y).filter (fun s => eligible s.visits),s.owner = i) ↔
      PairMatch f x.shape y.shape i := by
  constructor
  · rintro ⟨s,hs,rfl⟩
    obtain ⟨ht,ok⟩ := List.mem_filter.mp hs
    exact (paired_candidate_iff f x y s.owner).mp ⟨s,seat_tape_row633 ht,ok⟩
  · intro h
    obtain ⟨s,run,eligible⟩ := (paired_candidate_iff f x y i).mpr h
    obtain ⟨_,_,_,_,_,_,_,own,_,_,_⟩ := computed_seat_has_written_head run
    exact ⟨s,List.mem_filter.mpr ⟨seat_tape_contains633 run,eligible⟩,own⟩

private def ordinaryElection633 : List Seat2 → Option Result
  | [] => none
  | [s] => some (.kept s.owner)
  | _::_::_ => some .ambiguous

private theorem ordinary_replay_after_k2_absent633 (xs : List InputSite) (tape : List Seat2)
    (no : inspectResult xs tape ≠ some .rejectedK2) :
    inspectResult xs tape = ordinaryElection633 (tape.filter (fun s => eligible s.visits)) := by
  unfold inspectResult at no ⊢
  split
  · rename_i h
    exact False.elim (no (by simp [h]))
  · rfl

/-- The actual result is exact, including the empty-safe case. A kept owner
is the sole ordinary match; two different rows are ambiguous regardless
of outputs. The pre-election K2 scan retains priority over either branch. -/
theorem repaired_election_exact633 (f : Source2) (x y : InputSite)
    (nodup : ∀ (i : Nat) (d : Impl2), f.rows[i]? = some (.impl d) →
      (d.heads.flatMap Pat.vars).Nodup) (o : Result) :
    inspectResult [x,y] (actualPairTape632 f x y) = some o ↔
      WideResultWritten f x.shape y.shape o := by
  have k2 := paired_k2_before_election_exact632 f x y nodup
  let hits := (actualPairTape632 f x y).filter (fun s => eligible s.visits)
  have hs (i : Nat) : (∃ s ∈ hits,s.owner = i) ↔ PairMatch f x.shape y.shape i :=
    election_support_exact633 f x y i
  have ordered : hits.Pairwise (fun a b => a.owner < b.owner) :=
    (seats_ordered633 f x y).filter _
  cases o with
  | rejectedK2 => exact k2
  | kept i =>
    change _ ↔ ¬ RawCycleAtPosition f x.shape y.shape ∧ PairMatch f x.shape y.shape i ∧
      ∀ j, PairMatch f x.shape y.shape j → j = i
    constructor
    · intro run
      have no : inspectResult [x,y] (actualPairTape632 f x y) ≠ some .rejectedK2 := by
        rw [run]; simp
      refine ⟨fun h => no (k2.mpr h),?_⟩
      rw [ordinary_replay_after_k2_absent633 _ _ no] at run
      change ordinaryElection633 hits = some (.kept i) at run
      cases eh : hits with
      | nil => simp [eh,ordinaryElection633] at run
      | cons s ss =>
        cases ss with
        | nil =>
          have eq : s.owner = i := by simpa [eh,ordinaryElection633] using run
          exact ⟨(hs i).mp ⟨s,by simp [eh],eq⟩,fun j hj => by
            obtain ⟨a,ha,rfl⟩ := (hs j).mpr hj
            have same : a = s := by simpa [eh] using ha
            simpa [same] using eq⟩
        | cons a as => simp [eh,ordinaryElection633] at run
    · rintro ⟨no,hit,one⟩
      have nk : inspectResult [x,y] (actualPairTape632 f x y) ≠ some .rejectedK2 :=
        fun h => no (k2.mp h)
      obtain ⟨s,h,eq⟩ := (hs i).mpr hit
      have t : unique hits = some s := (unique_iff_ordered_key hits Seat2.owner (· < ·)
        Nat.lt_irrefl ordered s).mpr ⟨h,fun a ha => (one _ ((hs _).mp ⟨a,ha,rfl⟩)).trans eq.symm⟩
      rw [ordinary_replay_after_k2_absent633 _ _ nk]
      change ordinaryElection633 hits = _
      cases eh : hits with
      | nil => simp [eh,unique] at t
      | cons a as =>
        cases as with
        | nil =>
          have same : a = s := by simpa [eh,unique] using t
          simp [eh,ordinaryElection633,same,eq]
        | cons b bs => simp [eh,unique] at t
  | ambiguous =>
    change _ ↔ ¬ RawCycleAtPosition f x.shape y.shape ∧
      ∃ i j,i ≠ j ∧ PairMatch f x.shape y.shape i ∧ PairMatch f x.shape y.shape j
    constructor
    · intro run
      have no : inspectResult [x,y] (actualPairTape632 f x y) ≠ some .rejectedK2 := by
        rw [run]; simp
      refine ⟨fun h => no (k2.mpr h),?_⟩
      rw [ordinary_replay_after_k2_absent633 _ _ no] at run
      change ordinaryElection633 hits = some .ambiguous at run
      cases eh : hits with
      | nil => simp [eh,ordinaryElection633] at run
      | cons s ss =>
        cases ss with
        | nil => simp [eh,ordinaryElection633] at run
        | cons a as =>
          have os := (List.pairwise_cons.mp (eh ▸ ordered)).1 a (by simp)
          exact ⟨s.owner,a.owner,Nat.ne_of_lt os,(hs _).mp ⟨s,by simp [eh],rfl⟩,
            (hs _).mp ⟨a,by simp [eh],rfl⟩⟩
    · rintro ⟨no,i,j,ne,hi,hj⟩
      have nk : inspectResult [x,y] (actualPairTape632 f x y) ≠ some .rejectedK2 :=
        fun h => no (k2.mp h)
      obtain ⟨s,h1,e1⟩ := (hs i).mpr hi
      obtain ⟨a,h2,e2⟩ := (hs j).mpr hj
      rw [ordinary_replay_after_k2_absent633 _ _ nk]
      change ordinaryElection633 hits = _
      cases eh : hits with
      | nil => simp [eh] at h1
      | cons u us => cases us with
        | nil =>
          have eu : s = u := by simpa [eh] using h1
          have ev : a = u := by simpa [eh] using h2
          exact False.elim (ne (e1.symm.trans ((congrArg Seat2.owner (eu.trans ev.symm)).trans e2)))
        | cons v vs => simp [eh,ordinaryElection633]

/-- A raw ordinary match or an actual raw cycle is sufficient to
manufacture a result, independently of any reported election. -/
theorem repaired_election_exists633 (f : Source2) (x y : InputSite)
    (nodup : ∀ (i : Nat) (d : Impl2), f.rows[i]? = some (.impl d) →
      (d.heads.flatMap Pat.vars).Nodup)
    (h : (∃ i, PairMatch f x.shape y.shape i) ∨ RawCycleAtPosition f x.shape y.shape) :
    ∃ o, inspectResult [x,y] (actualPairTape632 f x y) = some o := by
  have k2 := paired_k2_before_election_exact632 f x y nodup
  by_cases yes : RawCycleAtPosition f x.shape y.shape
  · exact ⟨_,k2.mpr yes⟩
  · have no := fun h => yes (k2.mp h)
    obtain ⟨i,hi⟩ := h.resolve_right yes
    obtain ⟨s,seen,_⟩ := (election_support_exact633 f x y i).mpr hi
    rw [ordinary_replay_after_k2_absent633 _ _ no]
    generalize eq : (actualPairTape632 f x y).filter (fun s => eligible s.visits) = ls at seen ⊢
    cases ls with
    | nil => simp at seen
    | cons k ks => cases ks <;> exact ⟨_,rfl⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
