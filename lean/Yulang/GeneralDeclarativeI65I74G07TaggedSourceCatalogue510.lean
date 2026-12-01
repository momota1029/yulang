import Yulang.GeneralDeclarativeI65I74G07AuthoredJoinedFrame510
import Yulang.GeneralDeclarativeI65I74G07OriginalVisitCode510

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open RetainedFull445 (FullProblem)
open GeneralDeclarations (Checked)
open GeneralDeclarativeI65 (WrittenJoinEvent381)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)

inductive OriginalFrameSource510 (p : FullProblem) (q : I72.Request) where
  | ordered : PinnedFrameInputs510 p q → OriginalFrameSource510 p q
  | joined (e : WrittenJoinEvent381 p.old.state.core) (same : e.request = q)
      (checked : Checked (authoredRegistry p.old.state.core.current))

def realizeTaggedSource510 {p : FullProblem} {q : I72.Request} :
    OriginalFrameSource510 p q → Option (ActualEventCell509 p q)
  | .ordered source => (buildFrameFromPinnedSource510 source).bind realizeCheckedSelectedFrame509
  | .joined event same known => (readActualJoinedEvent510 (p:=p) event known).map (same ▸ ·)

/-- The same exact full request is checked before either branch is tried. -/
abbrev TaggedPhysicalSource510 (p : FullProblem) := Σ q, OriginalFrameSource510 p q

def loadTaggedSource510 {p : FullProblem} (rows : List (TaggedPhysicalSource510 p))
    (q : I72.Request) (slot : Nat) : Option (OriginalFrameSource510 p q) :=
  letI := requestEq509
  match rows[slot]? with
  | none => none
  | some ⟨old,x⟩ => if same : old = q then some (same ▸ x) else none

theorem tagged_source_stays_at_its_exact_physical_request510 {p : FullProblem}
    (rows : List (TaggedPhysicalSource510 p)) (q : I72.Request) (slot : Nat)
    (x : OriginalFrameSource510 p q) :
    loadTaggedSource510 rows q slot = some x ↔ rows[slot]? = some ⟨q,x⟩ := by
  letI := requestEq509
  cases found : rows[slot]? with
  | none => simp [loadTaggedSource510,found]
  | some row =>
    obtain ⟨old,source⟩ := row
    by_cases same : old = q
    · subst old
      simp [loadTaggedSource510,found]
    · constructor
      · intro falseSlot; simp [loadTaggedSource510,found,same] at falseSlot
      · intro unequal
        exact False.elim (same (congrArg Sigma.fst (Option.some.inj unequal)))

def readOriginalTaggedEvent510 {p : FullProblem} (rows : List (TaggedPhysicalSource510 p)) :
    ReadActualEvents509 p := fun q slot =>
  (loadTaggedSource510 rows q slot).bind realizeTaggedSource510

theorem tagged_event_read_has_a_single_unchanged_source_route510 {p : FullProblem}
    (rows : List (TaggedPhysicalSource510 p)) (q : I72.Request) (slot : Nat)
    (e : ActualEventCell509 p q) :
    readOriginalTaggedEvent510 rows q slot = some e ↔
      ∃ choice : OriginalFrameSource510 p q, rows[slot]? = some ⟨q,choice⟩ ∧
        realizeTaggedSource510 choice = some e := by
  simp only [readOriginalTaggedEvent510,Option.bind_eq_some_iff,tagged_source_stays_at_its_exact_physical_request510]

def taggedMatchingSlots510 {p : FullProblem} (rs : List (TaggedPhysicalSource510 p)) (q : I72.Request) : List Nat :=
  (List.range rs.length).filter fun i => (loadTaggedSource510 rs q i).isSome

def locateUniqueTaggedEvent510 {p : FullProblem} (rows : List (TaggedPhysicalSource510 p)) :
    LocateSourceEvent510 p := fun q =>
  match taggedMatchingSlots510 rows q with
  | [i] => (readOriginalTaggedEvent510 rows q i).map fun e => (i,e)
  | _ => none

theorem tagged_source_location_uses_the_same_physical_event_checker510 {p : FullProblem}
    (rows : List (TaggedPhysicalSource510 p)) (q : I72.Request) (i : Nat)
    (e : ActualEventCell509 p q) (actual : locateUniqueTaggedEvent510 rows q = some (i,e)) :
    readOriginalTaggedEvent510 rows q i = some e := by
  unfold locateUniqueTaggedEvent510 at actual
  split at actual
  · obtain ⟨other,checked,eq⟩ := Option.map_eq_some_iff.mp actual
    cases eq
    exact checked
  · contradiction

theorem original_mixed_visit_plan_replays_without_switching_any_authored_lanes510 {p : FullProblem}
    (rows : List (TaggedPhysicalSource510 p)) (depth : Nat) (q : I72.Request) (w : TreeCode509)
    (planned : planVisitTree510 (locateUniqueTaggedEvent510 rows) depth q = some w) :
    ∃ t, replayOriginalTree509 (readOriginalTaggedEvent510 rows) q w = some t :=
  every_derived_original_visit_plan_replays_without_moving_any_event510 (locateUniqueTaggedEvent510 rows)
    (readOriginalTaggedEvent510 rows) (tagged_source_location_uses_the_same_physical_event_checker510 rows)
    depth q w ((source_visit_planner_reflects_and_preserves_the_independent_ordered_plan510 ..).mp planned)

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
