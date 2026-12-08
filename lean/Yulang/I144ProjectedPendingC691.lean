import Yulang.I144EffectContrastC691

/-! The finite guard gate can honestly say pending even on a typable
assigned source program. The returned model still gives exact readback. -/
namespace Yulang.I144.C691.ProjectedPending
open C690.Interface (Typed)
open CommonEffectRequestGeneration (Computation)
open Yulang.I143.C679.LetEta (comp_refl)
open C690.ValuationObstruction (positive)
open C691.ComposedValidation (unsupported unsupportedProg unsettled projected_guard_retained)

theorem projected_guard_positive : ∃ out, Typed unsupportedProg positive out := by
  refine ⟨unsettled.code.read positive,(unsettled.exact positive _).mpr ⟨?_,comp_refl _⟩⟩
  refine ⟨⟨⟨⟨trivial,⟨⟨trivial,comp_refl _⟩,trivial,Common.exactEmpty_below_width⟩,?_⟩,
    ⟨_,rfl⟩⟩,?_⟩,trivial,trivial⟩
  · exact (CommonRecordTargetProfiles.subtype_emptyRecord_iff _).mpr rfl
  · exact Common.subtype_refl _

def atMask := C690.FiniteApplication.valuation ComposedValidation.boolMask

theorem projected_guard_positive_at_mask : ∃ out, Typed unsupportedProg atMask out := by
  have fits : Common.Subtype (.base .bool) (atMask 0) :=
    ((Common.common_union_is_join _ _ _).mp (Common.subtype_refl _)).1
  refine ⟨unsettled.code.read atMask,(unsettled.exact atMask _).mpr ⟨?_,comp_refl _⟩⟩
  refine ⟨⟨⟨⟨trivial,⟨⟨trivial,⟨fits,Common.rowEmpty_le _⟩⟩,trivial,Common.exactEmpty_below_width⟩,?_⟩,
    ⟨_,rfl⟩⟩,?_⟩,trivial,trivial⟩
  · exact (CommonRecordTargetProfiles.subtype_emptyRecord_iff _).mpr rfl
  · exact Common.subtype_refl _

theorem pending_does_not_refute_source :
    ComposedGate.validate unsupported ComposedValidation.boolMask (Composed.candidate unsupportedProg) = .pending unsettled ∧
      ∃ out, Typed unsupportedProg (C690.FiniteApplication.valuation ComposedValidation.boolMask) out :=
  ⟨projected_guard_retained,projected_guard_positive_at_mask⟩

end Yulang.I144.C691.ProjectedPending
