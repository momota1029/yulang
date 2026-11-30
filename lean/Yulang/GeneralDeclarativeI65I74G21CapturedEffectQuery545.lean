import Yulang.GeneralDeclarativeI65I74G21OriginalCapturedFrameExact545

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535.FixedEffect545
open GeneralDeclarativeI65 (State Model Fits)
open Core.PresenceGeneration (RowTerm)
open Common (rowLe)

abbrev SourceQuery := RowTerm Nat × RowTerm Nat
def lowerQuestion (q : SourceQuery) : Term × Term := (lowerSourceRow q.1,lowerSourceRow q.2)

def answerCaptured (s : State) (table : List (List Common.Occurrence)) (q : SourceQuery) : Option Answer := do
  let (k,cs,_) ← capturedFrameData s
  pure (decideRows (supportedProfiles table) (capturedPremises k cs) (lowerQuestion q))

def sourceQueryHolds (q : SourceQuery) (m : Model) : Prop :=
  rowLe (q.1.eval CommonNominalFullCarrier.model m.assignment) (q.2.eval CommonNominalFullCarrier.model m.assignment)

theorem lowered_query_reads_the_actual_written_source_row_goal
    (q : SourceQuery) (m : Model) (f : Rows) :
    rowLe ((lowerQuestion q).1.rows (fun n => (m.assignment n).2) f)
      ((lowerQuestion q).2.rows (fun n => (m.assignment n).2) f) ↔ sourceQueryHolds q m := by
  simp only [lowerQuestion,sourceQueryHolds,original_row_lowering_keeps_every_occurrence]

theorem every_scoped_captured_answer_has_the_original_source_fit_and_refutation_meaning
    {s : State} {seed : Model} {k : CapturedArrow} {cs kept} {table : List (List Common.Occurrence)}
    (data : capturedFrameData s = some (k,cs,kept))
    (cap : k.assigns seed.assignment (supportRows table))
    (seedOk : Fits (retainedValueSeedFrame543 s kept) seed) (q : SourceQuery) :
    (answerCaptured s table q = some .noModel ↔ ¬ ∃ m, ScopedFit s seed m) ∧
    (answerCaptured s table q = some .implied ↔ (∃ m, ScopedFit s seed m) ∧
       ∀ m, ScopedFit s seed m → sourceQueryHolds q m) ∧
    (answerCaptured s table q = some .refuted ↔ ∃ m, ScopedFit s seed m ∧ ¬ sourceQueryHolds q m) := by
  let f := supportRows table
  have give (m : Model) (h : ScopedFit s seed m) :
      fits (capturedPremises k cs) (fun n => (m.assignment n).2) f :=
    every_scoped_original_fit_checks_its_derived_fixed_row_constraints data cap h
  have take (r : Rows) (h : fits (capturedPremises k cs) r f) :
      ScopedFit s seed (rebuildCaptured s seed r) :=
    (every_solution_in_the_captured_frame_reconstructs_a_scoped_original_fit data cap seedOk h).1
  have ex : (∃ r, fits (capturedPremises k cs) r f) ↔ ∃ m, ScopedFit s seed m :=
    ⟨fun ⟨r,h⟩ => ⟨_,take r h⟩,fun ⟨m,h⟩ => ⟨_,give m h⟩⟩
  have all : (∀ r, fits (capturedPremises k cs) r f →
      rowLe ((lowerQuestion q).1.rows r f) ((lowerQuestion q).2.rows r f)) ↔
      ∀ m, ScopedFit s seed m → sourceQueryHolds q m := by
    constructor
    · intro h m good
      exact (lowered_query_reads_the_actual_written_source_row_goal q m f).mp (h _ (give m good))
    · intro h r good
      exact (lowered_query_reads_the_actual_written_source_row_goal q (rebuildCaptured s seed r) f).mpr
        (h _ (take r good))
  have bad : (∃ r, fits (capturedPremises k cs) r f ∧
      ¬ rowLe ((lowerQuestion q).1.rows r f) ((lowerQuestion q).2.rows r f)) ↔
      ∃ m, ScopedFit s seed m ∧ ¬ sourceQueryHolds q m := by
    constructor
    · rintro ⟨r,good,no⟩
      exact ⟨_,take r good,fun h => no ((lowered_query_reads_the_actual_written_source_row_goal q
        (rebuildCaptured s seed r) f).mpr h)⟩
    · rintro ⟨m,good,no⟩
      exact ⟨_,give m good,fun h => no ((lowered_query_reads_the_actual_written_source_row_goal q m f).mp h)⟩
  have answer := three_answers_keep_inconsistency_and_refutation_separate (actual_finite_anchor_support_certifies_coverage_and_realizability table)
    (c := capturedPremises k cs) (q := lowerQuestion q)
  have eval : answerCaptured s table q = some (decideRows (supportedProfiles table) (capturedPremises k cs) (lowerQuestion q)) := by
    unfold answerCaptured
    rw [data]
    rfl
  simp only [eval,Option.some.injEq]
  exact ⟨answer.1.trans (not_congr ex),answer.2.1.trans (and_congr ex all),answer.2.2.trans bad⟩

def materializeCapturedCounterfit (s : State) (seed : Model)
    (table : List (List Common.Occurrence)) (q : SourceQuery) : Option Model := do
  let (k,cs,_) ← capturedFrameData s
  let rows ← executeCounterfit table (capturedPremises k cs) (lowerQuestion q)
  pure (rebuildCaptured s seed rows)

theorem materialized_captured_counterfit_is_a_real_original_scoped_model_preserving_native_syntax
    {s : State} {seed out : Model} {k : CapturedArrow} {cs kept} {table : List (List Common.Occurrence)}
    {q : SourceQuery} (data : capturedFrameData s = some (k,cs,kept))
    (cap : k.assigns seed.assignment (supportRows table))
    (seedOk : Fits (retainedValueSeedFrame543 s kept) seed)
    (got : materializeCapturedCounterfit s seed table q = some out) :
    ScopedFit s seed out ∧ out.nativeSyntax = seed.nativeSyntax ∧ ¬ sourceQueryHolds q out := by
  unfold materializeCapturedCounterfit at got
  rw [data] at got
  change (do let rows ← executeCounterfit table (capturedPremises k cs) (lowerQuestion q)
             pure (rebuildCaptured s seed rows)) = some out at got
  obtain ⟨r,eval,done⟩ := Option.bind_eq_some_iff.mp got
  cases Option.some.inj done
  obtain ⟨fit,o,_,yes,no⟩ := executable_fixed_effect_counterfit_builds_a_real_fit_with_a_real_failing_occurrence eval
  obtain ⟨old,nativeEq⟩ := every_solution_in_the_captured_frame_reconstructs_a_scoped_original_fit data cap seedOk fit
  exact ⟨old,nativeEq,fun h => no (((lowered_query_reads_the_actual_written_source_row_goal q
    (rebuildCaptured s seed r) (supportRows table)).mpr h) o yes)⟩

end Yulang.G21OriginalKind535.FixedEffect545
