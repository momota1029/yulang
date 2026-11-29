import Yulang.GeneralDeclarativeI65I74G07PinnedSourceEvents510

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open RetainedFull445 (FullProblem)

abbrev LocatedSourceEvent510 (p : FullProblem) (q : I72.Request) := Nat × ActualEventCell509 p q
abbrev LocateSourceEvent510 (p : FullProblem) := (q : I72.Request) → Option (LocatedSourceEvent510 p q)

def physicalSourceMatches510 {p : FullProblem} (rows : List (PhysicalPinnedSource510 p))
    (q : I72.Request) : List Nat :=
  (List.range rows.length).filter fun i => (loadPinnedPhysicalSource510 rows q i).isSome

theorem physical_match_membership_is_exact_for_full_request_510 {p : FullProblem}
    (rs : List (PhysicalPinnedSource510 p)) (q : I72.Request) (i : Nat) :
    i ∈ physicalSourceMatches510 rs q ↔ ∃ cell : PinnedFrameInputs510 p q, rs[i]? = some ⟨q,cell⟩ := by
  simp only [physicalSourceMatches510,List.mem_filter,List.mem_range,Option.isSome_iff_exists,
    a_pinned_input_is_only_at_its_exact_original_physical_request510]
  constructor
  · exact fun h => h.2
  · rintro ⟨cell,atCell⟩
    exact ⟨(List.getElem?_eq_some_iff.mp atCell).1,cell,atCell⟩

def locateUniquePinnedEvent510 {p : FullProblem} (rows : List (PhysicalPinnedSource510 p)) :
    LocateSourceEvent510 p := fun q =>
  match physicalSourceMatches510 rows q with
  | [i] => (readEventsFromPinnedInputs510 rows q i).map (fun e => (i,e))
  | _ => none

theorem unique_source_lookup_has_both_single_physical_address_and_exact_event510 {p : FullProblem}
    (rows : List (PhysicalPinnedSource510 p)) (q : I72.Request) (i : Nat)
    (e : ActualEventCell509 p q) :
    locateUniquePinnedEvent510 rows q = some (i,e) ↔
      physicalSourceMatches510 rows q = [i] ∧ readEventsFromPinnedInputs510 rows q i = some e := by
  unfold locateUniquePinnedEvent510
  split
  next j made =>
    constructor
    · intro got
      obtain ⟨e',atE,same⟩ := Option.map_eq_some_iff.mp got
      cases same
      exact ⟨made,atE⟩
    · rintro ⟨real,found⟩
      have same : j=i := (List.cons.inj (made.symm.trans real)).1
      subst j
      simp [found]
  next no =>
    constructor
    · intro h; contradiction
    · intro found
      exact False.elim (no _ found.1)

theorem two_different_physical_rows_are_not_resolved_by_their_payloads510 {p : FullProblem}
    (rows : List (PhysicalPinnedSource510 p)) (q : I72.Request) (i j : Nat)
    (sameRequestI : i ∈ physicalSourceMatches510 rows q)
    (sameRequestJ : j ∈ physicalSourceMatches510 rows q) (different : i ≠ j) :
    locateUniquePinnedEvent510 rows q = none := by
  cases got : locateUniquePinnedEvent510 rows q with
  | none => rfl
  | some cell =>
    obtain ⟨slot,event⟩ := cell
    have exact := (unique_source_lookup_has_both_single_physical_address_and_exact_event510 ..).mp got
    rw [exact.1] at sameRequestI sameRequestJ
    exact False.elim (different ((List.mem_singleton.mp sameRequestI).trans (List.mem_singleton.mp sameRequestJ).symm))

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
