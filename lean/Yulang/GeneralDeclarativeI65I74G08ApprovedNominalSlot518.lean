import Yulang.GeneralDeclarativeI65I74G08OriginalRoster518
import Yulang.GeneralDeclarativeI65I74G08ApprovedNominalRead517

set_option maxHeartbeats 28000000
set_option maxRecDepth 48000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517
open RetainedFull445 (FullProblem)
open GeneralDeclarations (Declaration Checked)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeI65 (WrittenJoinEvent381)
open CandidateTape485
open ResidualScope508 (ActualEventCell509 readActualJoinedEvent510)

/-- Only transport legacy evidence from the independently realized original
nominal event. No equality of role id alone, replacement lexical body, or
ordinary payload split creates a matched cell. The caller supplies the actual
roster coordinates independently. -/
def readApprovedNominalAtOriginalSlot518 {p : FullProblem} (rows : List Equation)
    (e : WrittenJoinEvent381 p.old.state.core) (q : e.request = p.old.root)
    (checked : Checked (authoredRegistry p.old.state.core.current)) (w : NominalWholeWitness517)
    (i ord : Nat) (d : Declaration) (_at : OriginalRosterCell485 p i (ord,d)) :
    Option (ActualCandidateAssessment518 p rows ord d) := do
  let original ← readApprovedNominalWhole517 (p:=p) e checked w
  let root : ActualEventCell509 p p.old.root := q ▸ original
  if h : root.1.frame.decl = d ∧ root.1.frame.ordinal = ord ∧ root.2.origin.visibleOrdinal = i then
    some (.matched (.legacy (h.1 ▸ root.2.origin.pick)))
  else none

theorem a_nominal_candidate_at_a_visible_slot_retains_the_independently_chosen_old_joined_event518
    {p : FullProblem} {rows : List Equation}
    (e : WrittenJoinEvent381 p.old.state.core) (q : e.request = p.old.root)
    (checked : Checked (authoredRegistry p.old.state.core.current)) (w : NominalWholeWitness517)
    (i ord : Nat) (d : Declaration) (atSource : OriginalRosterCell485 p i (ord,d))
    (c : ActualCandidateAssessment518 p rows ord d)
    (yes : readApprovedNominalAtOriginalSlot518 rows e q checked w i ord d atSource = some c) :
    ∃ old : ActualEventCell509 p e.request,
      readActualJoinedEvent510 e checked = some old ∧
      (q ▸ old : ActualEventCell509 p p.old.root).1.frame.ordinal = ord ∧
      (q ▸ old : ActualEventCell509 p p.old.root).2.origin.visibleOrdinal = i ∧
      ∃ typed : (q ▸ old : ActualEventCell509 p p.old.root).1.frame.decl = d,
        c = .matched (.legacy (typed ▸ (q ▸ old : ActualEventCell509 p p.old.root).2.origin.pick)) := by
  obtain ⟨old,nominal,run⟩ := Option.bind_eq_some_iff.mp yes
  dsimp only at run
  split at run
  · rename_i atRoot
    have oldRun := (the_nominal_lane_does_not_change_the_old_joined_event_or_accept_a_split_center517
      e checked w old nominal).1
    exact ⟨old,oldRun,atRoot.2.1,atRoot.2.2,atRoot.1,(Option.some.inj run).symm⟩
  · contradiction

theorem a_split_center_or_unrelated_nominal_occurrence_never_supplies_a_candidate_to_the_new_roster518
    {p : FullProblem} {rows : List Equation}
    (e : WrittenJoinEvent381 p.old.state.core) (q : e.request = p.old.root)
    (checked : Checked (authoredRegistry p.old.state.core.current)) (w : NominalWholeWitness517)
    (i ord : Nat) (d : Declaration) (atSource : OriginalRosterCell485 p i (ord,d))
    (bad : w.centers ≠ approvedOriginalJoinedCenters517 e ∨ w.occurrence ≠ e.request.occurrence) :
    readApprovedNominalAtOriginalSlot518 rows e q checked w i ord d atSource = none := by
  cases h : readApprovedNominalAtOriginalSlot518 rows e q checked w i ord d atSource with
  | none => rfl
  | some c =>
    obtain ⟨old,read,_⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,place,_,centers,_⟩ :=
      the_nominal_lane_does_not_change_the_old_joined_event_or_accept_a_split_center517 e checked w old read
    exact False.elim (bad.elim (fun neq => neq centers) (fun neq => neq place))

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
