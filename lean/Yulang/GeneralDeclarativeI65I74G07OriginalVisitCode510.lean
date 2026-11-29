import Yulang.GeneralDeclarativeI65I74G07UniqueSourceSlot510

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508

open RetainedFull445 (FullProblem)

def planVisitForest510 (go : I72.Request → Option TreeCode509) :
    List I72.Request → Option ForestCode509
  | [] => some .nil
  | q::qs => do
    let here ← go q
    let tail ← planVisitForest510 go qs
    pure (.cons here tail)

def planVisitTree510 {p : FullProblem} (source : LocateSourceEvent510 p) :
    Nat → I72.Request → Option TreeCode509
  | 0,_ => none
  | depth+1,q => do
    let (index,event) ← source q
    let forest ← planVisitForest510 (planVisitTree510 source depth) event.1.kids
    pure (.node index forest)

inductive OriginalOrderedForestPlan510 (R : I72.Request → TreeCode509 → Prop) :
    List I72.Request → ForestCode509 → Prop where
  | nil : OriginalOrderedForestPlan510 R [] .nil
  | cons : R q hd → OriginalOrderedForestPlan510 R qs tl →
      OriginalOrderedForestPlan510 R (q::qs) (.cons hd tl)

def OriginalOrderedVisitPlan510 {p : FullProblem} (source : LocateSourceEvent510 p) :
    Nat → (q : I72.Request) → TreeCode509 → Prop
  | 0,_,_ => False
  | depth+1,q,.node index children =>
    ∃ event, source q = some (index,event) ∧
      OriginalOrderedForestPlan510 (OriginalOrderedVisitPlan510 source depth) event.1.kids children

theorem ordered_forest_planning_exactly_follows_the_actual_request_list510
    (go : I72.Request → Option TreeCode509) (R : I72.Request → TreeCode509 → Prop)
    (exactGo : ∀ q t, go q = some t ↔ R q t) (qs : List I72.Request) (w : ForestCode509) :
    planVisitForest510 go qs = some w ↔ OriginalOrderedForestPlan510 R qs w := by
  induction qs generalizing w with
  | nil =>
    constructor
    · intro h; cases Option.some.inj h; exact .nil
    · intro h; cases h; rfl
  | cons q qs ih =>
    constructor
    · intro r
      unfold planVisitForest510 at r
      obtain ⟨one,oneEq,rest⟩ := Option.bind_eq_some_iff.mp r
      obtain ⟨tail,tailEq,conclusion⟩ := Option.bind_eq_some_iff.mp rest
      cases Option.some.inj conclusion
      exact .cons ((exactGo ..).mp oneEq) ((ih _).mp tailEq)
    · intro ev
      cases ev with
      | cons a b => simp [planVisitForest510,(exactGo ..).mpr a,(ih _).mpr b]

theorem source_visit_planner_reflects_and_preserves_the_independent_ordered_plan510 {p : FullProblem}
    (source : LocateSourceEvent510 p) (depth : Nat) (q : I72.Request) (w : TreeCode509) :
    planVisitTree510 source depth q = some w ↔ OriginalOrderedVisitPlan510 source depth q w := by
  induction depth generalizing q w with
  | zero => simp [planVisitTree510,OriginalOrderedVisitPlan510]
  | succ n ih =>
    cases w with
    | node index children =>
      constructor
      · intro made
        unfold planVisitTree510 at made
        obtain ⟨⟨i,event⟩,atRow,rest⟩ := Option.bind_eq_some_iff.mp made
        obtain ⟨actual,planned,result⟩ := Option.bind_eq_some_iff.mp rest
        cases Option.some.inj result
        exact ⟨event,atRow,(ordered_forest_planning_exactly_follows_the_actual_request_list510 _ _ ih ..).mp planned⟩
      · rintro ⟨event,origin,inside⟩
        have childrenMade := (ordered_forest_planning_exactly_follows_the_actual_request_list510 _ _ ih ..).mpr inside
        simp [planVisitTree510,origin,childrenMade]

theorem derived_visit_forest_replays_each_authored_child510 {p : FullProblem}
    (read : ReadActualEvents509 p) (R : I72.Request → TreeCode509 → Prop)
    (known : ∀ q w, R q w → ∃ t, replayOriginalTree509 read q w = some t) {qs w}
    (forest : OriginalOrderedForestPlan510 R qs w) :
    ∃ f, replayOriginalForest509 read qs w = some f := by
  induction forest with
  | nil => exact ⟨⟨[],.nil⟩,rfl⟩
  | cons here _ ih =>
    obtain ⟨⟨d,t⟩,atHead⟩ := known _ _ here
    obtain ⟨⟨ds,ts⟩,atRest⟩ := ih
    exact ⟨⟨d::ds,.cons t ts⟩,by simp [replayOriginalForest509,atHead,atRest]⟩

theorem every_derived_original_visit_plan_replays_without_moving_any_event510 {p : FullProblem}
    (source : LocateSourceEvent510 p) (read : ReadActualEvents509 p)
    (same : ∀ q index e, source q = some (index,e) → read q index = some e)
    (depth : Nat) (q : I72.Request) (w : TreeCode509)
    (plan : OriginalOrderedVisitPlan510 source depth q w) :
    ∃ t, replayOriginalTree509 read q w = some t := by
  induction depth generalizing q w with
  | zero => contradiction
  | succ n ih =>
    cases w with
    | node index children =>
      obtain ⟨event,origin,forest⟩ := plan
      obtain ⟨⟨ds,ts⟩,found⟩ := derived_visit_forest_replays_each_authored_child510 read _ ih forest
      exact ⟨⟨.node event.1.frame.decl.id ds,.node event.1 event.2 ts⟩,
        by simp [replayOriginalTree509,same _ _ _ origin,found]⟩

theorem uniquely_addressed_and_planned_source_replays_the_same_original_events510 {p : FullProblem}
    (rows : List (PhysicalPinnedSource510 p)) (depth : Nat) (q : I72.Request) (w : TreeCode509)
    (made : planVisitTree510 (locateUniquePinnedEvent510 rows) depth q = some w) :
    ∃ t, replayOriginalTree509 (readEventsFromPinnedInputs510 rows) q w = some t := by
  refine every_derived_original_visit_plan_replays_without_moving_any_event510 (locateUniquePinnedEvent510 rows)
    _ ?_ _ _ _ ((source_visit_planner_reflects_and_preserves_the_independent_ordered_plan510 ..).mp made)
  intro target i event got
  exact ((unique_source_lookup_has_both_single_physical_address_and_exact_event510 ..).mp got).2

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
