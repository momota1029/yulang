import Yulang.GeneralDeclarativeI65I74G07OrderedFrameFromTape510

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508

open GeneralDeclarations (Declaration)

/-- Indices are physical positions of the unspliced visible list. -/
abbrev AssessmentReader510 (s : GeneralDeclarativeI65.State) (q : I72.Request) :=
  Nat → (d : Declaration) → Option (Assessment s q d)

def replayAssessments510 {s q} (read : AssessmentReader510 s q) :
    (index : Nat) → (rows : List Declaration) → Option (CandidateTape s q rows)
  | _,[] => some .nil
  | i,d::ds => do
    let item ← read i d
    let rest ← replayAssessments510 read (i+1) ds
    pure (.next item rest)

/-- Independent per-slot relation for the exact indexed assessment tape. -/
inductive ExactAssessmentRead510 {s q} (read : AssessmentReader510 s q) :
    (i : Nat) → {rows : List Declaration} → CandidateTape s q rows → Prop where
  | nil : ExactAssessmentRead510 read i .nil
  | cons : read i d = some a → ExactAssessmentRead510 read (i+1) t →
      ExactAssessmentRead510 read i (.next a t)

theorem replayed_tape_iff_every_assessment_was_read_at_its_original_index510 {s q}
    (read : AssessmentReader510 s q) (i : Nat) (rows : List Declaration)
    (tape : CandidateTape s q rows) :
    replayAssessments510 read i rows = some tape ↔ ExactAssessmentRead510 read i tape := by
  induction tape generalizing i with
  | nil => exact ⟨fun _ => .nil,fun _ => rfl⟩
  | @next d ds a t ih =>
    constructor
    · intro ran
      unfold replayAssessments510 at ran
      obtain ⟨one,r,ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨tail,rec,ran⟩ := Option.bind_eq_some_iff.mp ran
      cases Option.some.inj ran
      exact .cons r ((ih _).mp rec)
    · intro every
      cases every with
      | cons first rest =>
        simp [replayAssessments510,first,(ih _).mpr rest]

def checkVisibleAssessments510 {s q} (read : AssessmentReader510 s q) :
    Option (CandidateTape s q (visible s q)) :=
  replayAssessments510 read 0 (visible s q)

theorem replay_never_skips_a_slot_without_a_checked_assessment510 {s q}
    (read : AssessmentReader510 s q) (i : Nat) (rows : List Declaration) (j : Nat)
    (d : Declaration) (located : rows[j]? = some d) (missing : read (i+j) d = none) :
    replayAssessments510 read i rows = none := by
  induction rows generalizing i j with
  | nil => simp at located
  | cons first rest ih =>
    cases j with
    | zero =>
      simp at located
      cases located
      have m : read i d = none := by simpa using missing
      simp [replayAssessments510,m]
    | succ n =>
      have got : rest[n]? = some d := by simpa using located
      have noneAt : read (i+1+n) d = none := by
        rw [show i+1+n = i+(n+1) by omega]; exact missing
      have restNone := ih (i+1) n got noneAt
      cases now : read i first <;> simp [replayAssessments510,now,restNone]

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
