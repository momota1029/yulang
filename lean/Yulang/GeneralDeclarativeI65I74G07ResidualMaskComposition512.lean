import Yulang.GeneralDeclarativeI65I74ResidualModel508

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508

open CommonRoleCanonicalRows (Row capture residual normalize lookup normalize_of_unique normalize_unique)

theorem residual_filter_composes_exactly_without_reordering512 {A : Type}
    (row : Row A) (first last : List Nat) :
    residual last (residual first row) = residual (first ++ last) row := by
  simp only [residual,List.filter_filter]
  congr 1
  funext item
  by_cases f : item.1 ∈ first <;> by_cases l : item.1 ∈ last <;> simp [f,l]

theorem already_masked_canonical_row_has_unique_visible_labels512 {A : Type}
    (row : Row A) (mask : List Nat) :
    ((capture mask row).map Prod.fst).Nodup := by
  unfold capture residual
  exact (normalize_unique row).sublist ((List.filter_sublist ..).map Prod.fst)

theorem successive_stable_masks_equal_one_union_mask_in_literal_row_order512 {A : Type}
    (row : Row A) (first last : List Nat) :
    capture last (capture first row) = capture (first ++ last) row := by
  change residual last (normalize (capture first row)) = residual (first ++ last) (normalize row)
  rw [normalize_of_unique _ (already_masked_canonical_row_has_unique_visible_labels512 row first)]
  exact residual_filter_composes_exactly_without_reordering512 (normalize row) first last

theorem a_surviving_masked_payload_is_the_same_first_visible_original_payload512 {A : Type}
    (row : Row A) (first last : List Nat) (key : Nat) :
    lookup key (capture last (capture first row)) =
      if key ∈ first ++ last then none else lookup key row := by
  rw [successive_stable_masks_equal_one_union_mask_in_literal_row_order512]
  simp only [capture,CommonRoleCanonicalRows.lookup_residual,CommonRoleCanonicalRows.lookup_normalize]

theorem the_second_mask_preserves_the_exact_typed_terminal_and_original_survivors512
    (endpoint : EndpointShape508) (first last : List Nat) :
    (endpoint.remainder first).map (fun pair => (capture last pair.1,pair.2)) =
      endpoint.remainder (first ++ last) := by
  cases endTag : authoredEnd508 endpoint.ending <;>
    simp [EndpointShape508.remainder,endTag,successive_stable_masks_equal_one_union_mask_in_literal_row_order512]

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
