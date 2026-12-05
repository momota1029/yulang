import NominalAbsence658

open C658Bare C658Nominal
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655
open I125Upper643

namespace C658Nominal

def NominalAbsenceAt (files : List OriginalFile) (q : OriginalOccurrence) (v : NominalAbsence) : Prop :=
  ∃ f st n, FrontierWritten655 files q f ∧ upperEnvelopeMarker f.parts.receiver = true ∧
    UpperStaticWritten655 files f.entry q st ∧ st.faults = [] ∧
    st.terminal.receiver = .nominal n ∧ NominalAbsenceWritten f.entry n st.terminal.parts.method v

def readNominalAbsenceAt (files : List OriginalFile) (q : OriginalOccurrence) : Option NominalAbsence := do
  let f ← readFrontier655 files q
  let st ← readUpperStatic655 files f.entry q
  let .nominal n := st.terminal.receiver | none
  if upperEnvelopeMarker f.parts.receiver && decide (st.faults = []) then
    readNominalAbsence f.entry n st.terminal.parts.method
  else none

/-- Whole bounded nominal absence is from the original files and
occurrence. Neither a predecoded receiver nor a claimed declaration
absence is part of the executable input. -/
theorem nominal_absence_at_exact658 (files : List OriginalFile) (q : OriginalOccurrence) (v : NominalAbsence) :
    readNominalAbsenceAt files q = some v ↔ NominalAbsenceAt files q v := by
  constructor
  · intro h
    unfold readNominalAbsenceAt at h
    obtain ⟨f,fr,a⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨st,sr,last⟩ := Option.bind_eq_some_iff.mp a
    split at last
    · rename_i n recv
      split at last
      · rename_i p
        obtain ⟨mark,clean⟩ := Bool.and_eq_true_iff.mp p
        exact ⟨f,st,n,(frontier_exact655 _ _ _).mp fr,mark,
          (upper_static_exact655 _ _ _ _).mp sr,of_decide_eq_true clean,recv,
          (nominal_absence_exact658 _ _ _ _).mp last⟩
      · contradiction
    · contradiction
  · rintro ⟨f,st,n,fr,mark,sr,clean,recv,w⟩
    simp [readNominalAbsenceAt,(frontier_exact655 _ _ _).mpr fr,(upper_static_exact655 _ _ _ _).mpr sr,
      recv,mark,clean,(nominal_absence_exact658 _ _ _ _).mpr w]

theorem bare_result_recovers_exactly658 (files : List OriginalFile) (q : OriginalOccurrence) (b : BareNominal) :
    readNominalAbsenceAt files q = some (.bare b) ↔ readBareGap files q = some b := by
  rw [nominal_absence_at_exact658,bare_gap_exact658]
  rfl

/-- A supported absence leaves the legacy final result absent. This is
not a new nominal role classifier, much less a no-role conclusion. -/
theorem authored_nominal_absence_excluded_from_old_upper658
    {files : List OriginalFile} {q : OriginalOccurrence} {v : NominalAbsence}
    (h : NominalAbsenceAt files q v) : runFinalView655 files q = none := by
  obtain ⟨f,st,n,fr,marker,scope,clean,term,w⟩ := h
  exact C657Fallback.marked_upper_without_written_member657 fr marker scope clean
    (nominal_absence_has_no_upper_choice658 term w)

#print axioms nominal_absence_at_exact658
#print axioms bare_result_recovers_exactly658
#print axioms authored_nominal_absence_excluded_from_old_upper658
end C658Nominal
