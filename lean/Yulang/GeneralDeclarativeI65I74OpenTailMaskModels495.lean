import Yulang.GeneralDeclarativeI65I74IndexedWidthMaskRead495
import Yulang.GeneralDeclarativeI65I74OpenTailModels414

namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414
open CommonNominalFullCarrier (Ty mask record Equivalent)
open Checker408 (Problem)

theorem existing_exact_open_input_allows_both_mask_name_results495
    {s q} (a : OpenInput s q) (onlyOrigin : s.core.origins = [a.origin]) :
    ∃ good bad : I72.Model,
      Fits s good ∧ Fits s bad ∧
      Equivalent (mask [a.label] (good.assignment a.root).1) (good.assignment a.tail).1 ∧
      ¬ Equivalent (mask [a.label] (bad.assignment a.root).1) (bad.assignment a.tail).1 := by
  let hiddenValue : Ty := record a.label (.base .int) .emptyRecord
  let good := modelWithTail414 a .emptyRecord
  let bad := modelWithTail414 a hiddenValue
  have goodRoot : (good.assignment a.root).1 = record a.label (.base .int) .emptyRecord := by
    simp [good,modelWithTail414] <;> rfl
  have badRoot : (bad.assignment a.root).1 = record a.label (.base .int) hiddenValue := by
    simp [bad,modelWithTail414] <;> rfl
  refine ⟨good,bad,any_model_tail_fits_original_input414 a onlyOrigin _,
    any_model_tail_fits_original_input414 a onlyOrigin _,?_,?_⟩
  · rw [goodRoot,model_tail_is_exact414 a .emptyRecord]
    exact (masked_parent_is_raw_width_tail_iff495 a.label (.base .int) []).mpr (by simp)
  · rw [badRoot,model_tail_is_exact414 a hiddenValue]
    intro same
    have no := (masked_parent_is_raw_width_tail_iff495 a.label (.base .int)
      [(a.label,.base .int)]).mp same
    exact no (by simp)

/-- This still has the exact C414 pending report in both fitting
models. In particular truth of one model-level disguise does not
choose the pending report's input in the real source. -/
theorem same_checked_pending_report_has_two_mask_name_outcomes495 (p : Problem) (w : OpenWire)
    (pending : check p pendingReport (.openTail w) = true)
    (only : ∀ v : OpenVerified p, replayOpen414 p w = some v →
      p.state.core.origins = [v.pending.input.origin]) :
    ∃ a : OpenInput p.state p.root, ∃ good bad : I72.Model,
      Fits p.state good ∧ Fits p.state bad ∧
      Equivalent (mask [a.label] (good.assignment a.root).1) (good.assignment a.tail).1 ∧
      ¬ Equivalent (mask [a.label] (bad.assignment a.root).1) (bad.assignment a.tail).1 ∧
      ReportEvidence p.state good p.root pendingReport ∧
      ReportEvidence p.state bad p.root pendingReport := by
  obtain ⟨v,value,_⟩ := checked_open_tail_reflects_original414 p pendingReport w pending
  obtain ⟨good,bad,g,b,yes,no⟩ :=
    existing_exact_open_input_allows_both_mask_name_results495 v.pending.input (only v value)
  exact ⟨v.pending.input,good,bad,g,b,yes,no,(check_sound p _ _ pending).2 good g,
    (check_sound p _ _ pending).2 bad b⟩

end Yulang.GeneralDeclarativeI65.I72.OpenTail414
