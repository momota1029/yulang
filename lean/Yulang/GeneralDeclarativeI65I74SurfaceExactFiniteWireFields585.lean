import Yulang.GeneralDeclarativeI65I74SurfaceRecursivePositiveWireGoal585

/-! Lossless finite equality views, not the proposed source checker.
No registry certificate, current state or model is encoded in these
views. Both directions include *every* existing report and wire field. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
namespace RootRouting584

open CommonRoleOutermostResolver (Dictionary)

mutual
  private def compareDict (first last : Dictionary) : Decidable (first = last) := by
    cases first with
    | node k xs =>
      cases last with
      | node j ys =>
        letI := compareDicts xs ys
        exact decidable_of_iff (k = j ∧ xs = ys) (by simp)
  private def compareDicts (first last : List Dictionary) : Decidable (first = last) := by
    cases first with
    | nil => cases last <;> exact inferInstance
    | cons a xs =>
      cases last with
      | nil => exact isFalse (by intro h; cases h)
      | cons b ys =>
        letI := compareDict a b
        letI := compareDicts xs ys
        exact decidable_of_iff (a = b ∧ xs = ys) (by simp)
end

local instance : DecidableEq Dictionary := compareDict

structure ReportFields where
  callSite : Span
  dictionary : CommonRoleOutermostResolver.Dictionary
  body : BodyOrigin
  child : Option (Nat × Span × BodyOrigin)
  writes : List (Nat × Span)
  deriving DecidableEq

def reportFields (r : SelectedReport) : ReportFields :=
  ⟨r.callSite,r.dictionary,r.rootBody,r.child,r.writes⟩

def restoreReport (r : ReportFields) : SelectedReport :=
  ⟨r.callSite,r.dictionary,r.body,r.child,r.writes⟩

theorem report_field_roundtrip (r : SelectedReport) : restoreReport (reportFields r) = r := by
  cases r
  rfl

theorem report_fields_equal_iff_same_report (a b : SelectedReport) :
    reportFields a = reportFields b ↔ a = b := by
  constructor
  · intro byFields
    exact (report_field_roundtrip a).symm.trans
      ((congrArg restoreReport byFields).trans (report_field_roundtrip b))
  · exact congrArg reportFields

structure WireFields where
  rootOrdinal : Nat
  childOrdinal : Option Nat
  receiverRowOrdinal : Nat
  rawAddresses : List Nat
  rootMarks : List (Nat × CandidateMark)
  childMarks : List (Nat × CandidateMark)
  steps : List (Nat × Nat)
  deriving DecidableEq

def wireFields (w : SurfaceWire) : WireFields :=
  ⟨w.rootOrdinal,w.childOrdinal,w.receiverRowOrdinal,w.rawAddresses,w.rootMarks,w.childMarks,w.steps⟩

def restoreWire (w : WireFields) : SurfaceWire :=
  ⟨w.rootOrdinal,w.childOrdinal,w.receiverRowOrdinal,w.rawAddresses,w.rootMarks,w.childMarks,w.steps⟩

theorem wire_field_roundtrip (w : SurfaceWire) : restoreWire (wireFields w) = w := by
  cases w
  rfl

theorem wire_fields_equal_iff_same_wire (a b : SurfaceWire) :
    wireFields a = wireFields b ↔ a = b := by
  constructor
  · intro byFields
    exact (wire_field_roundtrip a).symm.trans
      ((congrArg restoreWire byFields).trans (wire_field_roundtrip b))
  · exact congrArg wireFields

def compareFiniteWireFields (ra rb : SelectedReport) (wa wb : SurfaceWire) : Bool :=
  decide (reportFields ra = reportFields rb ∧ wireFields wa = wireFields wb)

theorem finite_wire_field_compare_iff (ra rb : SelectedReport) (wa wb : SurfaceWire) :
    compareFiniteWireFields ra rb wa wb = true ↔ ra = rb ∧ wa = wb := by
  simp only [compareFiniteWireFields,decide_eq_true_eq,report_fields_equal_iff_same_report,
    wire_fields_equal_iff_same_wire]

end RootRouting584
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
