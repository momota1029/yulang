import Yulang.GeneralDeclarativeI65I74G14OriginalEndpointRead528

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalProjection528

open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeDemand320 (Bounds)
open RepeatedCenters421 (eqRow eq_row421)

theorem a_successful_original_endpoint_read_has_both_exact_physical_source_ordinals528
    {s : GeneralDeclarativeI65.State} {slot label : Nat} {w : EndpointAddresses528}
    {o : EndpointHead423.Original s slot label}
    (read : readOriginalEndpoint528 s slot label w = some o) :
    s.origins[w.origin]? = some o.origin ∧
      s.current.ordinary.equations[w.equation]? =
        some (expectedEndpointRow528 slot label o.field o.residual) := by
  unfold readOriginalEndpoint528 at read
  split at read
  · nomatch read
  · rename_i origin seen
    split at read
    · rename_i own field tail spelled
      split at read
      · split at read
        · split at read
          · nomatch read
          · rename_i row equation
            split at read
            · rename_i matchRow
              have origLaw := (eq_row421 row (expectedEndpointRow528 slot label field tail)).mp matchRow
              cases Option.some.inj read
              exact ⟨seen,equation.trans (congrArg some origLaw)⟩
            · nomatch read
        · nomatch read
      · nomatch read
    · nomatch read

theorem original_endpoint_read_succeeds_exactly_at_its_own_two_source_positions528
    {s : GeneralDeclarativeI65.State} {slot label : Nat} (w : EndpointAddresses528)
    (o : EndpointHead423.Original s slot label) :
    readOriginalEndpoint528 s slot label w = some o ↔
      s.origins[w.origin]? = some o.origin ∧
      s.current.ordinary.equations[w.equation]? =
        some (expectedEndpointRow528 slot label o.field o.residual) := by
  exact ⟨a_successful_original_endpoint_read_has_both_exact_physical_source_ordinals528,
    fun ok => original_endpoint_and_retained_row_can_be_replayed_at_their_exact_original_addresses528
      o w ok.1 ok.2⟩

theorem every_read_projection_endpoint_pair_preserves_all_four_physical_source_addresses528
    {s : GeneralDeclarativeI65.State} {arg : Capture} {label : Nat}
    (b : Bounds s.current.ordinary arg) (lo hi : EndpointAddresses528)
    (result : EndpointHead423.Inputs s arg label)
    (seen : readOriginalProjectionEndpoints528 s arg label b lo hi = some result) :
    ((s.origins[lo.origin]? = some result.lower.origin) ∧
      s.current.ordinary.equations[lo.equation]? =
        some (expectedEndpointRow528 arg.lower label result.lower.field result.lower.residual)) ∧
    ((s.origins[hi.origin]? = some result.upper.origin) ∧
      s.current.ordinary.equations[hi.equation]? =
        some (expectedEndpointRow528 arg.upper label result.upper.field result.upper.residual)) := by
  obtain ⟨lower, low, remain⟩ := Option.bind_eq_some_iff.mp seen
  obtain ⟨upper, high, assembled⟩ := Option.bind_eq_some_iff.mp remain
  cases Option.some.inj assembled
  exact ⟨a_successful_original_endpoint_read_has_both_exact_physical_source_ordinals528 low,
    a_successful_original_endpoint_read_has_both_exact_physical_source_ordinals528 high⟩

end Yulang.GeneralDeclarativeI65.I72.OriginalProjection528
