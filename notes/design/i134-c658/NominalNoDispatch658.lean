import NominalAbsenceAt658
import FallbackWithProducer658

open C658 C658Nominal
open C657Fallback (ClosedLiteralFallbackWritten657 runClosedLiteralFallback657
  closed_literal_fallback_exact657 runExtendedFallback657)
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

namespace C658Nominal

/-- The auxiliary absence certificate does not reopen either old
dispatch or the separate literal-only fallback. It is evidence of
missing nominal upper members, not a nominal role decision. -/
theorem nominal_absence_has_no_literal_dispatch658
    {files : List OriginalFile} {q : OriginalOccurrence} {v : NominalAbsence}
    (h : NominalAbsenceAt files q v) :
    runReport files q = none := by
  have old := authored_nominal_absence_excluded_from_old_upper658 h
  obtain ⟨fr,st,n,source,_,scope,_,terminal,_⟩ := h
  have lit : runClosedLiteralFallback657 files q = none := by
    cases rd : runClosedLiteralFallback657 files q with
    | none => rfl
    | some r =>
      obtain ⟨f',s',field,_,_,_,orig,stat,isField,_,_,_,_,_,_⟩ :=
        (closed_literal_fallback_exact657 _ _ _).mp rd
      have fe := Option.some.inj (((frontier_exact655 _ _ _).mpr orig).symm.trans
        ((frontier_exact655 _ _ _).mpr source))
      subst f'
      have se := Option.some.inj (((upper_static_exact655 _ _ _ _).mpr stat).symm.trans
        ((upper_static_exact655 _ _ _ _).mpr scope))
      subst s'
      rw [terminal] at isField
      cases isField
  simp [runReport,runExtendedFallback657,old,lit]

theorem literal_dispatch_cannot_supply_nominal_absence658
    {files : List OriginalFile} {q : OriginalOccurrence} {r : Report658}
    (reported : runReport files q = some r) :
    readNominalAbsenceAt files q = none := by
  cases read : readNominalAbsenceAt files q with
  | none => rfl
  | some v =>
    have no := nominal_absence_has_no_literal_dispatch658 ((nominal_absence_at_exact658 _ _ _).mp read)
    rw [no] at reported
    contradiction

#print axioms nominal_absence_has_no_literal_dispatch658
#print axioms literal_dispatch_cannot_supply_nominal_absence658
end C658Nominal
