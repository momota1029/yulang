import Yulang.GeneralDeclarativeI65I74G08GuardedLowerReadiness520

set_option maxHeartbeats 24000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeLowerKnown321 (Ready)
open GeneralDeclarations (Declaration)
open CandidateTape485

/-- The typed upstream witness determines the lane explicitly. In the
new negative lane the given numeric witness must name precisely the
independently certified center, and the whole source demand is ready. -/
def ReadyOriginalInputAt520 {p : FullProblem} {s : SourceLedger502 p} {rows : List Equation}
    (wire : OriginalAssessmentInput520 p rows) {i ord d} (cell : OriginalRosterCell485 p i (ord,d)) :
    GuardedG08Assessment520 s rows i ord d → Prop
  | .unchanged a => wire i ord d cell = some (.inl a)
  | .guarded r => wire i ord d cell = some (.inr (literalOuterWire520 r)) ∧ Ready s.backed p.old.root.demand

theorem every_ready_read_is_exactly_its_original_provided_positive_pending_or_guarded_cell520
    {p : FullProblem} {s : SourceLedger502 p} {rows : List Equation}
    (wire : OriginalAssessmentInput520 p rows) {i ord d} (cell : OriginalRosterCell485 p i (ord,d))
    (c : GuardedG08Assessment520 s rows i ord d) :
    readGuardedAssessment520 s (requireOriginalLowersBeforeNewRivals520 s wire) i ord d cell = some c ↔
      ReadyOriginalInputAt520 wire cell c := by
  cases c with
  | guarded r =>
    exact any_ready_guarded_negative_cites_an_original_same_center_wire_and_no_unknown_lower520 s wire cell r
  | unchanged c =>
    change _ ↔ wire i ord d cell = some (.inl c)
    have sameVerdict : ∀ filtered : OriginalAssessmentInput520 p rows,
        readGuardedAssessment520 s filtered i ord d cell = some (.unchanged c) ↔
          filtered i ord d cell = some (.inl c) := by
      intro filtered
      unfold readGuardedAssessment520
      cases read : filtered i ord d cell with
      | none => simp
      | some result =>
        cases result with
        | inl a => simp
        | inr w =>
          cases checked : readGuardedOuterRival520 s i ord d w <;> simp [checked]
    rw [sameVerdict]
    cases code : wire i ord d cell with
    | none => simp [requireOriginalLowersBeforeNewRivals520,code]
    | some item =>
      cases item with
      | inl a => simp [requireOriginalLowersBeforeNewRivals520,code]
      | inr w =>
        cases checked : allOriginalLowersReady520 s <;>
          simp [requireOriginalLowersBeforeNewRivals520,code,checked]

inductive ReadyOriginalInputTape520 {p : FullProblem} {s : SourceLedger502 p} {rows : List Equation}
    (wire : OriginalAssessmentInput520 p rows) :
    {i : Nat} → {ds : List Declaration} → GuardedG08Roster520 s rows i ds → Prop where
  | nil : ReadyOriginalInputTape520 wire .nil
  | cons {i ord d ds} {cell : OriginalRosterCell485 p i (ord,d)}
      {a : GuardedG08Assessment520 s rows i ord d} {tail : GuardedG08Roster520 s rows (i+1) ds}
      (here : ReadyOriginalInputAt520 wire cell a) (rest : ReadyOriginalInputTape520 wire tail) :
      ReadyOriginalInputTape520 wire (.cons cell a tail)

theorem the_exact_zipped_original_input_tape_is_equivalent_to_the_ready_full_read520
    {p : FullProblem} {s : SourceLedger502 p} {rows : List Equation} {i ds}
    (wire : OriginalAssessmentInput520 p rows) (t : GuardedG08Roster520 s rows i ds) :
    readGuardedG08Roster520
      (readGuardedAssessment520 s (requireOriginalLowersBeforeNewRivals520 s wire)) i ds = some t ↔
      ReadyOriginalInputTape520 wire t := by
  rw [complete_guarded_tape_roundtrips_iff_every_actual_slot_reads_back520]
  constructor
  · intro all
    induction all with
    | nil => exact .nil
    | cons read _ ih =>
      exact .cons ((every_ready_read_is_exactly_its_original_provided_positive_pending_or_guarded_cell520
        wire _ _).mp read) ih
  · intro all
    induction all with
    | nil => exact .nil
    | cons here _ ih =>
      exact .cons ((every_ready_read_is_exactly_its_original_provided_positive_pending_or_guarded_cell520
        wire _ _).mpr here) ih

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
