import Yulang.GeneralDeclarativeI65I74G08PlainNominalDisjoint517

set_option maxHeartbeats 21000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517
open RetainedFull445 (FullProblem)
open ResidualScope508 (ActualEventCell509 readActualJoinedFrame510 readActualJoinedEvent510
  realizeCheckedSelectedFrame509)
open GeneralDeclarativeI65 (WrittenJoinEvent381)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralDeclarations (Checked)
open GeneralDeclarativePriority321 (RootRecurs)

structure NominalWholeWitness517 where
  occurrence : List Nat
  ordinal : Nat
  centers : List (Nat × Nat)

def approvedOriginalJoinedCenters517 {s : GeneralDeclarativeI65.State}
    (e : WrittenJoinEvent381 s) : List (Nat × Nat) :=
  let h := e.authored.head
  [(h.firstBinder,h.actualValue),(h.lastBinder,h.actualValue)]

/-- This lane starts only from an already-authored joined event. Failure
here does not classify any unchecked nonplain head. -/
def readApprovedNominalWhole517 {p : FullProblem} (e : WrittenJoinEvent381 p.old.state.core)
    (checked : Checked (authoredRegistry p.old.state.core.current)) (w : NominalWholeWitness517) :
    Option (ActualEventCell509 p e.request) := do
  if w.occurrence = e.request.occurrence ∧ w.centers = approvedOriginalJoinedCenters517 e then
    let f ← readActualJoinedFrame510 (p:=p) e checked
    if w.ordinal = f.frame.ordinal then realizeCheckedSelectedFrame509 f else none
  else none

theorem the_nominal_lane_does_not_change_the_old_joined_event_or_accept_a_split_center517
    {p : FullProblem} (e : WrittenJoinEvent381 p.old.state.core)
    (checked : Checked (authoredRegistry p.old.state.core.current)) (w : NominalWholeWitness517)
    (actual : ActualEventCell509 p e.request)
    (yes : readApprovedNominalWhole517 e checked w = some actual) :
    readActualJoinedEvent510 e checked = some actual ∧
    w.occurrence = e.request.occurrence ∧
    w.ordinal = actual.1.frame.ordinal ∧
    w.centers = approvedOriginalJoinedCenters517 e ∧
    ∀ tag, (readPlainTagTree517 tag e.authored.head.written).isSome = false := by
  unfold readApprovedNominalWhole517 at yes
  split at yes
  · rename_i owns
    obtain ⟨f,captured,run⟩ := Option.bind_eq_some_iff.mp yes
    split at run
    · rename_i atOrdinal
      have same := (ResidualScope508.a_realized_catalogue_cell_has_only_its_original_frame_head_and_where_children509
        f actual run).1
      refine ⟨?_,owns.1,atOrdinal.trans (congrArg (·.ordinal) same).symm,owns.2,?_⟩
      · simp [readActualJoinedEvent510,captured,run]
      · exact a_certified_covariant_nominal_merge_is_not_read_as_a_plain_group517 e.authored.head
    · contradiction
  · contradiction

theorem each_original_approved_joined_event_has_its_unmodified_finite_center_witness517
    {p : FullProblem} (e : WrittenJoinEvent381 p.old.state.core)
    (checked : Checked (authoredRegistry p.old.state.core.current))
    (actual : ActualEventCell509 p e.request) (old : readActualJoinedEvent510 e checked = some actual) :
    ∃ w, readApprovedNominalWhole517 e checked w = some actual := by
  obtain ⟨f,chosen,run⟩ := Option.bind_eq_some_iff.mp old
  exact ⟨⟨e.request.occurrence,f.frame.ordinal,approvedOriginalJoinedCenters517 e⟩,
    by simp [readApprovedNominalWhole517,chosen,run]⟩

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
