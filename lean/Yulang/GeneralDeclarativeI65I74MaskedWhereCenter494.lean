import Yulang.GeneralDeclarativeI65I75EndpointHeadPremises423
import Yulang.GeneralDeclarativeRecordReconstruct330
import Yulang.GeneralDeclarativeI65I74OpenTailRule414

namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414
open GeneralDeclarativeWhere319 (Capture InInterval)
open CommonNominalFullCarrier (Ty Subtype Equivalent record mask subtype_trans)
open GeneralNominalCenteredHeadMatPatternSemantics (eqv_trans eqv_symm record_congr eqv_refl)
open GeneralDeclarativeDemand320 (bounds_sound)
open GeneralDeclarativeRecordChannel330 (project)
open GeneralDeclarativeRecordReconstruct330 (reconstruct)

theorem authored_literal_integer_field_fits494 {s : I72.State} {coord label : Nat}
    (seen : EndpointHead423.Original s.core coord label)
    (written : intRow seen.field ∈ s.core.current.ordinary.equations)
    (m : I72.Model) (fit : Fits s m) :
    Equivalent (m.assignment seen.field).1 (.base .int) :=
  fit.1.1.2 _ written

/-- A real *semantic* center with the literal int field and its own
mask, even when no center equation or residual name is present.
Neither lexical capture nor the where child is produced here. -/
theorem original_endpoint_int_fields_reassemble_the_masked_center494
    {s : I72.State} {a : Capture} {label : Nat}
    (ends : EndpointHead423.Inputs s.core a label)
    (lowerInt : intRow ends.lower.field ∈ s.core.current.ordinary.equations)
    (upperInt : intRow ends.upper.field ∈ s.core.current.ordinary.equations)
    (m : I72.Model) (fit : Fits s m) :
    Equivalent (m.assignment a.center).1
      (record label (.base .int) (mask [label] (m.assignment a.center).1)) ∧
    EndpointHead423.Meaning ends m := by
  have intervals := EndpointHead423.source_endpoints_have_projected_meaning423 ends m fit
  obtain ⟨required,readReq,reqLo,reqHi⟩ := intervals.required
  obtain ⟨optional,readOpt,optLo,optHi⟩ := intervals.optional
  have lowField := authored_literal_integer_field_fits494 ends.lower lowerInt m fit
  have highField := authored_literal_integer_field_fits494 ends.upper upperInt m fit
  have req : Equivalent required (.base .int) :=
    ⟨subtype_trans reqHi highField.1,subtype_trans lowField.2 reqLo⟩
  have opt : Equivalent optional (.base .int) :=
    ⟨subtype_trans optHi highField.1,subtype_trans lowField.2 optLo⟩
  have lo : Equivalent (m.assignment a.lower).1 (EndpointHead423.value ends.lower m) :=
    fit.1.1.2 _ ends.lower.equation
  have hi : Equivalent (m.assignment a.upper).1 (EndpointHead423.value ends.upper m) :=
    fit.1.1.2 _ ends.upper.equation
  have bounds := bounds_sound ends.bounds m.assignment fit.1.1
  have rebuilt := reconstruct (subtype_trans lo.2 bounds.1) (subtype_trans bounds.2 hi.1)
    readReq readOpt (eqv_trans req (eqv_symm opt))
  exact ⟨eqv_trans rebuilt (record_congr label req (eqv_refl _)),intervals⟩

end Yulang.GeneralDeclarativeI65.I72.OpenTail414
