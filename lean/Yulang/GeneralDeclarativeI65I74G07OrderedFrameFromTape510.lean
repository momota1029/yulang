import Yulang.GeneralDeclarativeI65I74G07PositionedTape510

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508

open RetainedFull445 (FullProblem)
open GeneralDeclarations (Declaration DeclarationChecked)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralDeclarativeEmissionForest322 (Placement)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeFrameReadback325 (sourceNames)
open GeneralDeclarativeProducedNames325 (exact_input)
open OpenTail414 (checkRawDemandCycle496 check_raw_demand_cycle_exact496)

structure TapeWinner510 {s q} (t : CandidateTape s q (visible s q)) where
  hit : PositionedHit510 t
  one : positionedHits510 t = [hit]
  picked : TapedMatch s q t hit.row

/-- No selection may be constructed before the existing raw test or
while an actual tape item is still awaiting independent evidence. -/
def uniqueTapeWinner510 {s q} (t : CandidateTape s q (visible s q)) : Option (TapeWinner510 t) :=
  if clear : checkRawDemandCycle496 s.current.ordinary q.demand = false then
    if settled : t.waits = false then
      match seen : positionedHits510 t with
      | [h] =>
        some ⟨h,seen,⟨fun recycles => Bool.noConfusion
          (clear.symm.trans ((check_raw_demand_cycle_exact496 ..).mpr recycles)),
          settled,by simpa [seen] using (positioned_hits_project_to_the_entire_original_live_scan510 t).symm⟩⟩
      | _ => none
    else none
  else none

theorem original_singleton_scan_builds_exactly_its_positive_winner510 {s q}
    (t : CandidateTape s q (visible s q)) (h : PositionedHit510 t)
    (clear : checkRawDemandCycle496 s.current.ordinary q.demand = false)
    (settled : t.waits = false) (one : positionedHits510 t = [h]) :
    ∃ u : TapeWinner510 t, uniqueTapeWinner510 t = some u ∧ u.hit = h := by
  unfold uniqueTapeWinner510
  simp only [clear,settled,dite_eq_left]
  split
  next actual eq =>
    have same : actual = h := List.cons.inj (eq.symm.trans one) |>.1
    exact ⟨_,rfl,same⟩
  next excludes =>
    have bad := excludes h one
    contradiction

theorem no_winner_when_original_raw_root_cycles510 {s q}
    (t : CandidateTape s q (visible s q))
    (cycle : checkRawDemandCycle496 s.current.ordinary q.demand = true) :
    uniqueTapeWinner510 t = none := by simp [uniqueTapeWinner510,cycle]

theorem no_winner_while_an_original_candidate_waits510 {s q}
    (t : CandidateTape s q (visible s q)) (wait : t.waits = true) :
    uniqueTapeWinner510 t = none := by
  unfold uniqueTapeWinner510
  split <;> simp [wait]

abbrev CheckedVisible510 (s : GeneralDeclarativeI65.State) (q : I72.Request) :=
  ∀ row ∈ visible s q, DeclarationChecked (authoredRegistry s.current).constructors
    (authoredRegistry s.current).roles row

def orderedCapture510 {s q row} : SourceHead s q row → Option (Nat → Capture)
  | .ordered cap _ => some cap
  | .joined _ => none

theorem frame_from_ordered_origin_copies_all_three_capture_coordinates510 {s q row}
    {t : CandidateTape s q (visible s q)} (o : SelectedHeadOrigin395 (row:=row) t)
    (place : Placement) (cap : Nat → Capture) (checked : CheckedVisible510 s q)
    (same : orderedCapture510 o.pick.head = some cap) :
    let f := frameAtSource395 o.pick.inScope o.rawOrdinal o.authored place cap
    (∀ n ∈ row.inputNames, f.names.input n = cap n) ∧
    match o.pick.head with
    | .ordered before _ => ∀ n ∈ row.inputNames, (f.names.input n).center = (before n).center
    | .joined read => ∀ n ∈ row.inputNames, (f.names.input n).center = read.actualValue := by
  let f := frameAtSource395 o.pick.inScope o.rawOrdinal o.authored place cap
  have every (n : Nat) (inside : n ∈ row.inputNames) : f.names.input n = cap n :=
    exact_input (checked row o.pick.inScope) inside
  refine ⟨every,?_⟩
  cases hd : o.pick.head with
  | ordered before _ =>
    have eq : before = cap := Option.some.inj (by simpa [hd,orderedCapture510] using same)
    intro n inside
    rw [eq]
    exact congrArg Capture.center (every n inside)
  | joined _ => simp [hd,orderedCapture510] at same

/-- Reconstruct the original body from a complete candidate tape and
independently allocated placement. No selected event, output, dictionary,
or post-write model is supplied. The joined lane remains out of scope. -/
def buildOrderedFrameFromTape510 {p : FullProblem} {q : I72.Request}
    (t : CandidateTape p.old.state.core q (visible p.old.state.core q))
    (place : Placement) (checked : CheckedVisible510 p.old.state.core q) :
    Option (OriginalSelectedFrame509 p q) := do
  let winner ← uniqueTapeWinner510 t
  let origin ← readPositionedOrigin510 winner.hit
  match old : origin.pick.head with
  | .joined _ => none
  | .ordered cap _ =>
    let f := frameAtSource395 origin.pick.inScope origin.rawOrdinal origin.authored place cap
    pure ⟨f,t,winner.picked,origin,rfl,checked winner.hit.row origin.pick.inScope,
      by
        simp only [old]
        intro n inside
        exact congrArg Capture.center (exact_input (checked winner.hit.row origin.pick.inScope) inside)⟩

theorem built_ordered_frames_have_exact_original_origin_and_placement510 {p : FullProblem} {q}
    (t : CandidateTape p.old.state.core q (visible p.old.state.core q))
    (place : Placement) (checked : CheckedVisible510 p.old.state.core q)
    (f : OriginalSelectedFrame509 p q)
    (made : buildOrderedFrameFromTape510 t place checked = some f) :
    f.tape = t ∧ f.frame.placement = place ∧
    ∃ cap, orderedCapture510 f.origin.pick.head = some cap ∧
      f.frame.input = cap ∧ ∀ n ∈ f.frame.decl.inputNames, f.frame.names.input n = cap n := by
  unfold buildOrderedFrameFromTape510 at made
  obtain ⟨u,_,rest⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨o,_,last⟩ := Option.bind_eq_some_iff.mp rest
  split at last
  next => contradiction
  next cap _ hd =>
    cases Option.some.inj last
    refine ⟨rfl,rfl,cap,?_,rfl,?_⟩
    · change orderedCapture510 o.pick.head = some cap
      exact congrArg orderedCapture510 hd
    · intro n inside
      exact exact_input (checked u.hit.row o.pick.inScope) inside

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
