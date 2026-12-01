import Yulang.GeneralDeclarativeI65I74G07OriginalVisitCode510

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open RetainedFull445 (FullProblem)

theorem every_original_where_edge_appends_one_occurrence_index510 {p : FullProblem} {q : I72.Request}
    (e : ActualEventCell509 p q) {child : I72.Request} (used : child ∈ e.1.kids) :
    child.occurrence.length = q.occurrence.length+1 := by
  unfold Event.kids frameWhereKids400 GeneralDeclarativeI65.children at used
  obtain ⟨⟨d,i⟩,_,rfl⟩ := List.mem_map.mp used
  simp

def maxCatalogueOccurrence510 {p : FullProblem} : List (PhysicalPinnedSource510 p) → Nat
  | [] => 0
  | a::as => max a.1.occurrence.length (maxCatalogueOccurrence510 as)

theorem every_physical_table_row_length_is_below_its_maximum510 {p : FullProblem}
    (rows : List (PhysicalPinnedSource510 p)) (a : PhysicalPinnedSource510 p) (seen : a ∈ rows) :
    a.1.occurrence.length ≤ maxCatalogueOccurrence510 rows := by
  induction rows with
  | nil => cases seen
  | cons x xs ih =>
    rcases List.mem_cons.mp seen with rfl|other
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih other) (Nat.le_max_right _ _)

theorem unique_source_success_fixes_a_row_under_the_physical_occurrence_bound510 {p : FullProblem}
    (rows : List (PhysicalPinnedSource510 p)) (q : I72.Request) (j : Nat)
    (e : ActualEventCell509 p q) (actual : locateUniquePinnedEvent510 rows q = some (j,e)) :
    q.occurrence.length ≤ maxCatalogueOccurrence510 rows := by
  have atSlot := (unique_source_lookup_has_both_single_physical_address_and_exact_event510 ..).mp actual
  have occurs : j ∈ physicalSourceMatches510 rows q := by simp [atSlot.1]
  obtain ⟨c,h⟩ := (physical_match_membership_is_exact_for_full_request_510 ..).mp occurs
  exact every_physical_table_row_length_is_below_its_maximum510 rows ⟨q,c⟩ (List.mem_of_getElem? h)

inductive ReachableSourceRequest510 {p : FullProblem} (source : LocateSourceEvent510 p)
    (root : I72.Request) : I72.Request → Prop where
  | root : ReachableSourceRequest510 source root root
  | child : ReachableSourceRequest510 source root parent →
      source parent = some (i,e) → q ∈ e.1.kids → ReachableSourceRequest510 source root q

def SourceCatalogueClosed510 {p : FullProblem}
    (source : LocateSourceEvent510 p) (root : I72.Request) : Prop :=
  ∀ q, ReachableSourceRequest510 source root q → ∃ i e, source q = some (i,e)

theorem a_forest_plan_addresses_every_child_in_its_original_order510
    {P : I72.Request → TreeCode509 → Prop} {qs code}
    (plan : OriginalOrderedForestPlan510 P qs code) {q : I72.Request} (seen : q ∈ qs) :
    ∃ t, P q t := by
  induction plan with
  | nil => cases seen
  | cons known _ ih =>
    rcases List.mem_cons.mp seen with rfl|next
    · exact ⟨_,known⟩
    · exact ih next

theorem any_finite_successful_plan_requires_a_closed_source_catalogue510 {p : FullProblem}
    (source : LocateSourceEvent510 p) (root : I72.Request)
    (depth : Nat) (t : TreeCode509) (plan : OriginalOrderedVisitPlan510 source depth root t) :
    SourceCatalogueClosed510 source root := by
  have available (q : I72.Request) (h : ReachableSourceRequest510 source root q) :
      ∃ limit w, OriginalOrderedVisitPlan510 source limit q w := by
    induction h with
    | root => exact ⟨depth,t,plan⟩
    | child _ actual childAt ih =>
      obtain ⟨limit,w,step⟩ := ih
      cases limit with
      | zero => contradiction
      | succ n =>
        cases w with
        | node index kids =>
          obtain ⟨event,exact,forest⟩ := step
          have event_eq := congrArg Prod.snd (Option.some.inj (exact.symm.trans actual))
          cases event_eq
          obtain ⟨w,here⟩ := a_forest_plan_addresses_every_child_in_its_original_order510 forest childAt
          exact ⟨n,w,here⟩
  intro q h
  obtain ⟨limit,w,step⟩ := available q h
  cases limit with
  | zero => contradiction
  | succ n =>
    cases w with
    | node index kids =>
      obtain ⟨e,actual,_⟩ := step
      exact ⟨index,e,actual⟩

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
