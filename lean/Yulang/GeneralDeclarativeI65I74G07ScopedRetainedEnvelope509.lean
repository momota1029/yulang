import Yulang.GeneralDeclarativeI65I74G07ReplaySelectedEnvelope509
import Yulang.GeneralDeclarativeI65I74ResidualSubgoal508

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open OpenTail414 (check_raw_K2_is_original_RootCycle496)

inductive ScopedWire509 where
  | rawOrValue (w : G07Wire508)
  | selected (w : CataloguedSelectedWire509)

def checkScopedEnvelope509 {p : FullProblem} (s : SourceLedger502 p) (read : ReadActualEvents509 p) :
    Sum Flat481.FlatReport G07Report508 → Sum Flat481.FlatWitness ScopedWire509 → Bool
  | .inl r,.inl w => Flat481.check_full_flat p r w
  | .inr .rawRoot,.inr (.rawOrValue w) => checkResidualScope508 s (.inr .rawRoot) (.inr w)
  | .inr (.values k lo hi),.inr (.rawOrValue w) =>
    checkResidualScope508 s (.inr (.values k lo hi)) (.inr w)
  | .inr (.selected k lo hi useKey r),.inr (.selected w) =>
    if rawRootBit508 p then false else checkCataloguedSelected509 s read k lo hi useKey r w
  | _,_ => false

def IndependentlyScopedReport509 {p : FullProblem} (s : SourceLedger502 p) (read : ReadActualEvents509 p) :
    G07Report508 → Prop
  | .rawRoot => ExactResidualReport508 p s .rawRoot
  | .values k lo hi => ExactResidualReport508 p s (.values k lo hi)
  | .selected k lo hi useKey r => CataloguedRetainedSelection509 s read k lo hi useKey r

private theorem scoped_raw_bit_false509 (p : FullProblem) :
    rawRootBit508 p = false ↔ ¬ RootCycle p.old.state p.old.root := by
  rw [← check_raw_K2_is_original_RootCycle496 p]
  change rawRootBit508 p = false ↔ ¬rawRootBit508 p = true
  cases rawRootBit508 p <;> decide

theorem scoped_catalogue_envelope_preserves_flat_and_the_original_raw_priority509
    {p : FullProblem} (s : SourceLedger502 p) (read : ReadActualEvents509 p) :
    (∀ r w, checkScopedEnvelope509 s read (.inl r) (.inl w) = Flat481.check_full_flat p r w) ∧
    (∀ r g w v, checkScopedEnvelope509 s read (.inl r) (.inr v) = false ∧
      checkScopedEnvelope509 s read (.inr g) (.inl w) = false) ∧
    (∀ r w, RootCycle p.old.state p.old.root → r ≠ .rawRoot →
      checkScopedEnvelope509 s read (.inr r) (.inr w) = false) := by
  refine ⟨fun _ _ => rfl,?_,?_⟩
  · intro r g w v
    cases g <;> exact ⟨rfl,rfl⟩
  · intro r w cycle other
    cases r with
    | rawRoot => exact False.elim (other rfl)
    | values k lo hi =>
      cases w with
      | selected => rfl
      | rawOrValue v => exact raw_priority_blocks_each_new_nonroot_report508 s (.values k lo hi) v cycle other
    | selected k lo hi useKey t =>
      cases w with
      | rawOrValue => rfl
      | selected =>
        simp [checkScopedEnvelope509,show rawRootBit508 p = true from
          (check_raw_K2_is_original_RootCycle496 p).mpr cycle]

theorem scoped_envelope_is_complete_for_independent_addressable_retained_reports509
    {p : FullProblem} (s : SourceLedger502 p) (read : ReadActualEvents509 p) (r : G07Report508) :
    (∃ w, checkScopedEnvelope509 s read (.inr r) (.inr w) = true) ↔ IndependentlyScopedReport509 s read r := by
  cases r with
  | rawRoot =>
    refine (Iff.intro ?_ ?_)
    · rintro ⟨w,checked⟩
      cases w with
      | selected => contradiction
      | rawOrValue v => exact (residual_scope_raw_iff_original_root_cycle508 s).mp ⟨v,checked⟩
    · intro h
      obtain ⟨v,h⟩ := (residual_scope_raw_iff_original_root_cycle508 s).mpr h
      exact ⟨.rawOrValue v,h⟩
  | values k lo hi =>
    constructor
    · rintro ⟨w,checked⟩
      cases w with
      | selected => contradiction
      | rawOrValue v => exact (residual_value_envelope_iff_original_receipt508 s k lo hi).mp ⟨v,checked⟩
    · intro h
      obtain ⟨v,ran⟩ := (residual_value_envelope_iff_original_receipt508 s k lo hi).mpr h
      exact ⟨.rawOrValue v,ran⟩
  | selected k lo hi useKey r =>
    constructor
    · rintro ⟨w,checked⟩
      cases w with
      | rawOrValue => contradiction
      | selected v =>
        cases raw : rawRootBit508 p with
        | true => simp [checkScopedEnvelope509,raw] at checked
        | false =>
          exact (selected_envelope_is_exact_for_the_independent_catalogued_retained_tree509 ..).mp
            ⟨v,by simpa [checkScopedEnvelope509,raw] using checked⟩
    · intro truth
      obtain ⟨v,ran⟩ := (selected_envelope_is_exact_for_the_independent_catalogued_retained_tree509 ..).mpr truth
      obtain ⟨d,t,a,addressed,frame,independent⟩ := truth
      exact ⟨.selected v,by simp [checkScopedEnvelope509,(scoped_raw_bit_false509 p).mpr independent.1,ran]⟩

theorem scoped_envelope_is_sound_in_every_fit_of_the_retained_original_snapshot509
    {p : FullProblem} (s : SourceLedger502 p) (read : ReadActualEvents509 p) (r : G07Report508)
    (w : ScopedWire509) (ran : checkScopedEnvelope509 s read (.inr r) (.inr w) = true)
    (m : I72.Model) (fit : FitsFull p.state m) : ExactResidualEvidence508 p s m r := by
  cases r with
  | rawRoot => exact (scoped_envelope_is_complete_for_independent_addressable_retained_reports509 ..).mp ⟨w,ran⟩
  | values k lo hi =>
    cases w with
    | selected => contradiction
    | rawOrValue v => exact residual_value_envelope_has_the_same_meaning_in_all_full_fits508 s k lo hi v ran m fit
  | selected k lo hi useKey r =>
    cases w with
    | rawOrValue => contradiction
    | selected v =>
      cases raw : rawRootBit508 p with
      | true => simp [checkScopedEnvelope509,raw] at ran
      | false =>
        exact retained_catalogue_selection_is_sound_in_every_model_of_that_snapshot509 s read k lo hi useKey r v
          (by simpa [checkScopedEnvelope509,raw] using ran) m fit

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
