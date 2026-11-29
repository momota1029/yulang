import Yulang.GeneralDeclarativeI65I74G07FiniteClosedCatalogue510

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open RetainedFull445 (FullProblem)

abbrev CompleteLocatedRows510 {p : FullProblem} (source : LocateSourceEvent510 p)
    (read : ReadActualEvents509 p) : Prop :=
  ∀ q index event, read q index = some event → source q = some (index,event)

private theorem genuine_child_plan_reifies_every_same_request_forest_code510 {p : FullProblem}
    (read : ReadActualEvents509 p) (R : I72.Request → TreeCode509 → Prop)
    (agrees : ∀ q planned original, R q planned →
      (replayOriginalTree509 read q original).isSome = true → planned = original)
    {qs planned} (known : OriginalOrderedForestPlan510 R qs planned)
    (original : ForestCode509) (realized : (replayOriginalForest509 read qs original).isSome = true) :
    planned = original := by
  induction known generalizing original with
  | nil =>
    cases original with
    | nil => rfl
    | cons _ _ => contradiction
  | cons atHead atTail ih =>
    cases original with
    | nil => contradiction
    | cons earlier rest =>
      obtain ⟨_,readTrue⟩ := Option.isSome_iff_exists.mp realized
      unfold replayOriginalForest509 at readTrue
      obtain ⟨atFirst,firstTrue,suffix⟩ := Option.bind_eq_some_iff.mp readTrue
      obtain ⟨atRest,restTrue,_⟩ := Option.bind_eq_some_iff.mp suffix
      have front := agrees _ _ _ atHead (Option.isSome_iff_exists.mpr ⟨atFirst,firstTrue⟩)
      have back := ih rest (Option.isSome_iff_exists.mpr ⟨atRest,restTrue⟩)
      cases front
      cases back
      rfl

theorem a_successfully_replayed_old_visit_is_the_same_physical_plan_when_located510 {p : FullProblem}
    (source : LocateSourceEvent510 p) (read : ReadActualEvents509 p)
    (all : CompleteLocatedRows510 source read) (depth : Nat)
    (q : I72.Request) (plan old : TreeCode509)
    (existsPlan : OriginalOrderedVisitPlan510 source depth q plan)
    (real : (replayOriginalTree509 read q old).isSome = true) :
    plan = old := by
  induction depth generalizing q plan old with
  | zero => contradiction
  | succ n ih =>
    cases plan with
    | node i children =>
      cases old with
      | node j earlier =>
        obtain ⟨x,atSource,plannedKids⟩ := existsPlan
        obtain ⟨_,oldReplayed⟩ := Option.isSome_iff_exists.mp real
        unfold replayOriginalTree509 at oldReplayed
        obtain ⟨y,atTable,rest⟩ := Option.bind_eq_some_iff.mp oldReplayed
        obtain ⟨forest,atKids,_⟩ := Option.bind_eq_some_iff.mp rest
        have same := Option.some.inj (atSource.symm.trans (all _ _ _ atTable))
        obtain ⟨position,cell⟩ := Prod.mk.inj same
        subst j y
        have childCodes := genuine_child_plan_reifies_every_same_request_forest_code510 read
          (OriginalOrderedVisitPlan510 source n) ih plannedKids earlier
          (Option.isSome_iff_exists.mpr ⟨forest,atKids⟩)
        cases childCodes
        rfl

def CatalogueRequestUnique510 {p : FullProblem} (rs : List (PhysicalPinnedSource510 p)) : Prop :=
  ∀ q i j, i ∈ physicalSourceMatches510 rs q → j ∈ physicalSourceMatches510 rs q → i = j

private theorem nodup_list_with_exactly_one_member_is_singleton510 {xs : List Nat} {i : Nat}
    (dup : xs.Nodup) (atI : i ∈ xs) (all : ∀ j ∈ xs, j=i) : xs = [i] := by
  cases xs with
  | nil => cases atI
  | cons first rest =>
    have head := all first List.mem_cons_self
    subst first
    cases rest with
    | nil => rfl
    | cons next rest =>
      have tail := all next (List.mem_cons_of_mem _ List.mem_cons_self)
      subst next
      exact False.elim ((List.nodup_cons.mp dup).1 List.mem_cons_self)

theorem every_read_event_in_an_address_unique_pinned_catalogue_is_located510 {p : FullProblem}
    (rows : List (PhysicalPinnedSource510 p)) (unique : CatalogueRequestUnique510 rows) :
    CompleteLocatedRows510 (locateUniquePinnedEvent510 rows) (readEventsFromPinnedInputs510 rows) := by
  intro q index event found
  obtain ⟨cell,atCell,_,_,_⟩ :=
    (pinned_event_success_provides_exact_slot_frame_reconstruction_and_outputs510 ..).mp found
  have atIndex : index ∈ physicalSourceMatches510 rows q :=
    (physical_match_membership_is_exact_for_full_request_510 ..).mpr ⟨cell,atCell⟩
  have nodup : (physicalSourceMatches510 rows q).Nodup := (List.nodup_range).filter _
  have one := nodup_list_with_exactly_one_member_is_singleton510 nodup atIndex
    (fun x atX => unique q x index atX atIndex)
  exact (unique_source_lookup_has_both_single_physical_address_and_exact_event510 ..).mpr ⟨one,found⟩

theorem an_address_unique_planner_reifies_every_old_successful_visit_code510 {p : FullProblem}
    (rows : List (PhysicalPinnedSource510 p)) (unique : CatalogueRequestUnique510 rows)
    (q : I72.Request) (planned prior : TreeCode509)
    (made : planAtTableBound510 rows q = some planned)
    (earlier : (replayOriginalTree509 (readEventsFromPinnedInputs510 rows) q prior).isSome = true) :
    planned = prior :=
  a_successfully_replayed_old_visit_is_the_same_physical_plan_when_located510
    (locateUniquePinnedEvent510 rows) (readEventsFromPinnedInputs510 rows)
    (every_read_event_in_an_address_unique_pinned_catalogue_is_located510 rows unique)
    (tableVisitDepth510 rows q) q planned prior
    ((source_visit_planner_reflects_and_preserves_the_independent_ordered_plan510 ..).mp made) earlier

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
