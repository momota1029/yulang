import Yulang.GeneralDeclarativeI65I74G07FullSubtractionComposition512

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open GeneralDeclarativeHead320 (Models)
open GeneralDeclarativeRecordSpine330 (Terminal)
open GeneralDeclarativeRecordResidual323 (withTail)
open GeneralDeclarativeEndpointRecord336 (interp)
open GeneralDeclarativeExactDelete337 (subtract congruent)
open GeneralNominalCommonBridge (Assignment)
open CommonNominalFullCarrier (Ty Subtype Equivalent)
open CommonNominalFullDemand (Environment AcceptAt)

theorem same_named_typed_value_supports_combined_deletion_even_if_terminal_is_opaque512
    {p : FullProblem} {s : SourceLedger502 p} {name rows ending}
    (authored : AuthoredEndpoint508 s name rows ending)
    (m : Assignment) (fit : Models p.old.state.core.current.ordinary m) (first last : List Nat) :
    Equivalent (subtract last (subtract first (m name).1))
      (subtract (first++last) (interp m (withTail rows ending))) := by
  rw [structural_subtraction_composes_by_union_on_every_regular_type512]
  exact congruent (first++last) (original_endpoint_read_compares_the_same_source_value_in_every_model508 authored m fit)

theorem an_open_endpoint_has_exact_double_mask_value_but_still_no_printed_remainder512
    {p : FullProblem} {s : SourceLedger502 p} {name}
    (endpoint : EndpointShape508) (authored : AuthoredEndpoint508 s name endpoint.rows endpoint.ending)
    (openTail : ¬Terminal endpoint.ending) (m : Assignment) (fit : Models p.old.state.core.current.ordinary m)
    (first last : List Nat) :
    Equivalent (subtract last (subtract first (m name).1))
      (subtract (first++last) (interp m (withTail endpoint.rows endpoint.ending))) ∧
    ((endpoint.remainder first).map fun pair =>
        (CommonRoleCanonicalRows.capture last pair.1,pair.2)) = none := by
  refine ⟨same_named_typed_value_supports_combined_deletion_even_if_terminal_is_opaque512 authored m fit first last,?_⟩
  rw [the_second_mask_preserves_the_exact_typed_terminal_and_original_survivors512]
  exact actual_open_rhs_has_no_fabricated_printed_remainder508 endpoint (first++last) openTail

private def emptyObservation512 : Environment Common.Row := ⟨fun _ => .bottom,fun _ => []⟩

theorem double_subtraction_never_equates_width_empty_with_exact_empty512
    (first last : List Nat) :
    ¬ Subtype (subtract last (subtract first (.emptyRecord : Ty)))
      (subtract last (subtract first (.exactEmpty : Ty))) := by
  intro below
  change Subtype (.emptyRecord : Ty) (.exactEmpty : Ty) at below
  let ask : CommonNominalFullDemand.Observation Common.Row := .optional 5 (.base .int)
  have exactAccepts : AcceptAt Common.rowLe 0 emptyObservation512 .exactEmpty (.atom ask) := by
    intro obs tested
    change obs = ask at tested
    subst obs
    change 5 ∉ ([] : List Nat) ∨ (CommonNominalFinite.Observation.base .int :
      CommonNominalFullDemand.Observation Common.Row) = .trivial
    exact Or.inl (by simp)
  have widthAccepts := below 0 0 emptyObservation512 (.atom ask) exactAccepts ask rfl
  change (CommonNominalFinite.Observation.base .int :
    CommonNominalFullDemand.Observation Common.Row) = .trivial at widthAccepts
  cases widthAccepts

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
