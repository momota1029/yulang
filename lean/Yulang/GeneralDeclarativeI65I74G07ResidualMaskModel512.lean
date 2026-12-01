import Yulang.GeneralDeclarativeI65I74G07ResidualMaskComposition512

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open CommonRoleCanonicalRows (Row capture)
open GeneralNominalCenteredHeadMatExpressions (Expr)
open GeneralDeclarativeHead320 (Models)
open GeneralDeclarativeRecordSpine330 (Terminal)
open GeneralDeclarativeRecordResidual323 (withTail)
open GeneralDeclarativeEndpointRecord336 (interp)
open GeneralDeclarativeExactDelete337 (subtract congruent monotone)
open GeneralDeclarativeExactDeleteAuth337 (canonical)
open CommonNominalFullCarrier (Equivalent)
open GeneralNominalCenteredHeadMatPatternSemantics (eqv_trans eqv_symm)
open GeneralNominalCommonBridge (Assignment)

theorem double_mask_of_a_closed_literal_has_exact_combined_typed_meaning512
    (m : Assignment) (row : Row Expr) {ending : Expr} (closed : Terminal ending)
    (first last : List Nat) :
    Equivalent (subtract last (subtract first (interp m (withTail row ending))))
      (interp m (withTail (capture (first ++ last) row) ending)) := by
  have h1 := congruent last (canonical first m row closed)
  have h2 := canonical last m (capture first row) closed
  change Equivalent (subtract last (interp m (withTail (capture first row) ending)))
    (interp m (withTail (capture last (capture first row)) ending)) at h2
  rw [successive_stable_masks_equal_one_union_mask_in_literal_row_order512] at h2
  exact eqv_trans h1 h2

theorem double_mask_is_equivalent_to_single_combined_mask_on_a_closed_typed_spine512
    (m : Assignment) (row : Row Expr) {ending : Expr} (closed : Terminal ending)
    (first last : List Nat) :
    Equivalent (subtract last (subtract first (interp m (withTail row ending))))
      (subtract (first ++ last) (interp m (withTail row ending))) := by
  exact eqv_trans (double_mask_of_a_closed_literal_has_exact_combined_typed_meaning512 m row closed first last)
    (eqv_symm (canonical (first ++ last) m row closed))

theorem every_old_model_reads_a_nested_mask_from_the_same_authored_endpoint512
    {p : FullProblem} {s : SourceLedger502 p} {name rows ending}
    (relative : AuthoredEndpoint508 s name rows ending) (closed : Terminal ending)
    (m : Assignment) (fits : Models p.old.state.core.current.ordinary m) (first last : List Nat) :
    Equivalent (subtract last (subtract first (m name).1))
      (interp m (withTail (capture (first ++ last) rows) ending)) := by
  exact eqv_trans (congruent last (congruent first
    (original_endpoint_read_compares_the_same_source_value_in_every_model508 relative m fits)))
    (double_mask_of_a_closed_literal_has_exact_combined_typed_meaning512 m rows closed first last)

theorem the_nested_mask_keeps_actual_lower_and_upper_original_bounds512
    {p : FullProblem} {s : SourceLedger502 p} {site : OriginalResidualSite508 p}
    {lower upper : EndpointShape508} (relative : ResidualInputs508 s site lower upper)
    (m : Model) (fit : Fits p.old.state m) (last : List Nat) :
    GeneralDeclarativeWhere319.InInterval
      (subtract last (subtract site.labels (m.assignment site.input.lower).1))
      (subtract last (subtract site.labels (m.assignment site.input.upper).1))
      (subtract last (subtract site.labels (m.assignment site.input.center).1)) := by
  have base := (exact_residual_value_and_interval_do_not_invent_a_center_row508 relative m fit).1
  exact ⟨monotone last base.1,monotone last base.2⟩

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
