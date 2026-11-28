import Yulang.GeneralDeclarativeI65I74ExactEndMaskBoundary495

namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414
open CommonNominalFullCarrier (Ty Row record mask observeTy Equivalent)
open CommonNominalFullDemand (Environment Observation ProbeAt ProbeStep MaskedProbeStep
  ProducerEq producerEq_iff_probe)
open GeneralDeclarativeRecordReconstruct330 (isField)
open GeneralNominalCenteredHeadMatPatternSemantics (eqv_refl eqv_trans record_congr)
open GeneralDeclarativeEndpointRecord336 (mask_equiv)

theorem mask_visible_prefix_leaves_its_payload_untouched495
    (hidden : List Nat) (label : Nat) (field tail : Ty) (visible : label ∉ hidden) :
    Equivalent (mask hidden (record label field tail)) (record label field (mask hidden tail)) := by
  have finite (depth : Nat) : ProducerEq Common.rowLe
      (observeTy depth (mask hidden (record label field tail)))
      (observeTy depth (record label field (mask hidden tail))) := by
    apply (producerEq_iff_probe _ _).mpr
    intro rank env obs
    cases rank <;> cases obs <;> simp [record,mask,observeTy,CommonNominalSyntax.Layer.evalAt,
      ProbeAt,ProbeStep,MaskedProbeStep,visible] <;> split <;> simp_all
  exact ⟨fun d => (finite d).1,fun d => (finite d).2⟩

def prefixWithTail495 : List (Nat × Ty) → Ty → Ty
  | [], tail => tail
  | (k,v)::more, tail => record k v (prefixWithTail495 more tail)

theorem width_nonfield_profile_extends_over_any_finite_prefix495
    (hidden : List Nat) (fields : List (Nat × Ty)) (tail : Ty)
    (atTail : HasWidthNonFieldProfile495 hidden tail) :
    HasWidthNonFieldProfile495 hidden (prefixWithTail495 fields tail) := by
  cases fields with
  | nil => exact atTail
  | cons one rest =>
    rcases one with ⟨key,val⟩
    intro depth rank env obs off
    cases rank <;> cases obs <;> simp_all [prefixWithTail495,record,mask,observeTy,
      CommonNominalSyntax.Layer.evalAt,ProbeAt,ProbeStep,MaskedProbeStep,isField]

/-- All actual repeated *outer* hidden positions are filtered, with
payloads and the masked terminator preserved. This is a semantic
identity, not a computed source term at any invented address. -/
theorem outer_mask_filters_finite_prefix_and_preserves_masked_terminal495
    (hidden : List Nat) (fields : List (Nat × Ty)) (tail : Ty)
    (atTail : HasWidthNonFieldProfile495 hidden tail) :
    Equivalent (mask hidden (prefixWithTail495 fields tail))
      (prefixWithTail495 (fields.filter fun row => !hidden.contains row.1) (mask hidden tail)) := by
  induction fields with
  | nil => exact eqv_refl _
  | cons first rest ih =>
    rcases first with ⟨key,val⟩
    by_cases buried : key ∈ hidden
    · have eta := (mask_hidden_prefix_cancels_iff495 hidden key val
        (prefixWithTail495 rest tail) buried).mpr
        (width_nonfield_profile_extends_over_any_finite_prefix495 hidden rest tail atTail)
      change Equivalent (mask hidden (record key val (prefixWithTail495 rest tail))) _
      simpa [List.filter_cons,buried] using eqv_trans eta ih
    · have eta := mask_visible_prefix_leaves_its_payload_untouched495 hidden key val
        (prefixWithTail495 rest tail) buried
      change Equivalent (mask hidden (record key val (prefixWithTail495 rest tail))) _
      simpa [List.filter_cons,prefixWithTail495,buried] using
        eqv_trans eta (record_congr key (eqv_refl val) ih)

end Yulang.GeneralDeclarativeI65.I72.OpenTail414
