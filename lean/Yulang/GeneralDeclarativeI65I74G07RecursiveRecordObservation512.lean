import Yulang.GeneralDeclarativeI65I74G07RegularRecordGapMeaning512

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508

open CommonNominalFullCarrier (Ty observeTy Equivalent Subtype record)
open CommonNominalFullDemand (Environment ProbeAt ProbeStep MaskedProbeStep)
open GeneralDeclarativeHead320 (Models)
open GeneralNominalCommonBridge (Assignment)

private def spineEnv512 : Environment Common.Row := ⟨fun _ => .bottom,fun _ => []⟩

def asksForRepeatedRecordField512 (label : Nat) : Nat → CommonNominalFinite.Observation Common.Row
  | 0 => .records
  | d+1 => .field label (asksForRepeatedRecordField512 label d)

def ReadsRecordFieldSpine512 (label depth : Nat) (t : Ty) : Prop :=
  ProbeAt Common.rowLe 0 spineEnv512 (observeTy depth t) (asksForRepeatedRecordField512 label depth)

private theorem spine_observation_is_preserved_by_lower_values512
    {a b : Ty} (below : Subtype a b) (label depth : Nat)
    (allowed : ReadsRecordFieldSpine512 label depth b) :
    ReadsRecordFieldSpine512 label depth a := by
  let obs := asksForRepeatedRecordField512 label depth
  exact below depth 0 spineEnv512 (.atom obs)
    (fun other h => by
      change other = obs at h
      subst other
      exact allowed) obs rfl

theorem a_real_record_fixed_point_reads_every_finite_repeated_field_observation512
    (label : Nat) (t : Ty) (fixed : Equivalent t (record label t .emptyRecord)) :
    ∀ depth, ReadsRecordFieldSpine512 label depth t := by
  intro depth
  induction depth with
  | zero =>
    exact spine_observation_is_preserved_by_lower_values512 fixed.1 label 0 trivial
  | succ depth ih =>
    apply spine_observation_is_preserved_by_lower_values512 fixed.1
    change ProbeAt Common.rowLe 0 spineEnv512
      (.record label (observeTy depth t) .emptyRecord)
      (.field label (asksForRepeatedRecordField512 label depth))
    simpa [ReadsRecordFieldSpine512,ProbeAt,ProbeStep,MaskedProbeStep] using ih

def finiteUniformRecordSpine512 (label : Nat) : Nat → Ty
  | 0 => .emptyRecord
  | depth+1 => record label (finiteUniformRecordSpine512 label depth) .emptyRecord

theorem a_finite_uniform_record_tower_does_not_fake_the_next_required_field512
    (label depth : Nat) :
    ¬ ReadsRecordFieldSpine512 label (depth+1) (finiteUniformRecordSpine512 label depth) := by
  induction depth with
  | zero => intro bad; exact bad
  | succ depth ih =>
    change ¬ ProbeAt Common.rowLe 0 spineEnv512
      (.record label (observeTy (depth+1) (finiteUniformRecordSpine512 label depth)) .emptyRecord)
      (.field label (asksForRepeatedRecordField512 label (depth+1)))
    simpa [ReadsRecordFieldSpine512,ProbeAt,ProbeStep,MaskedProbeStep] using ih

theorem every_model_of_the_real_record_gap_has_all_spine_observations_and_cannot_have_a_finite_uniform_root512
    (m : Assignment) (fit : Models actualRegularRecordGap512 m) :
    (∀ depth, ReadsRecordFieldSpine512 8 depth (m 0).1) ∧
      ∀ depth, ¬ Equivalent (m 0).1 (finiteUniformRecordSpine512 8 depth) := by
  have all := a_real_record_fixed_point_reads_every_finite_repeated_field_observation512 8 (m 0).1
    (every_fit_solves_a_real_recursive_record_equation_not_a_numeric_rank_equation512 m fit)
  exact ⟨all,fun depth wrong =>
    a_finite_uniform_record_tower_does_not_fake_the_next_required_field512 8 depth
      (spine_observation_is_preserved_by_lower_values512 wrong.2 8 (depth+1) (all (depth+1)))⟩

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
