import Yulang.GeneralDeclarativeI65I74G06PairedOwnerFixture501
import Yulang.GeneralDeclarativeI65I74G06SourceViewInvariance500

set_option maxHeartbeats 6000000

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498.Fixture500

private def canonicalOwners501 (link shape : Bool) : List Nat :=
  (if link then [77] else []) ++ (if shape then [88] else [])

private theorem canonicalOwnerMatrix501 (link shape ready : Bool) :
    runPaired501 (canonicalOwners501 link shape) ready = decide ((link && shape) = ready) := by
  cases link <;> cases shape <;> cases ready <;> decide +kernel

theorem same_real_original_packet_requires_both_owners_in_every_release_list501
    (released : List Nat) (link shape ready : Bool)
    (left : 77 ∈ released ↔ link = true) (right : 88 ∈ released ↔ shape = true) :
    runPaired501 released ready = decide ((link && shape) = ready) := by
  have first := paired_independent_completion_is_exact_regardless_of_release_order_duplicates_or_unknown_owners501
    link shape released left right
  have canonLeft : 77 ∈ canonicalOwners501 link shape ↔ link = true := by
    cases link <;> cases shape <;> decide +kernel
  have canonRight : 88 ∈ canonicalOwners501 link shape ↔ shape = true := by
    cases link <;> cases shape <;> decide +kernel
  have second := paired_independent_completion_is_exact_regardless_of_release_order_duplicates_or_unknown_owners501
    link shape (canonicalOwners501 link shape) canonLeft canonRight
  have same := g06_same_literal_packet_is_invariant_under_exact_support_table_presentation500
    first second (fun _ => Iff.rfl) (receipt500 .none) (fun _ _ => false)
    (.inr (g06AvailabilityReport500 ready (site500 .none).key)) (.inr packet500)
  exact same.trans (canonicalOwnerMatrix501 link shape ready)

theorem noisy_release_lists_do_not_replace_either_owner_or_reorder_the_original_packet501 :
    runPaired501 [99,88,88] false = true ∧ runPaired501 [99,77,77] false = true ∧
    runPaired501 [99,88,88] true = false ∧ runPaired501 [99,77,77] true = false ∧
    runPaired501 [88,99,77,77,88] true = true ∧ runPaired501 [77,88] false = false := by
  have h := same_real_original_packet_requires_both_owners_in_every_release_list501
  exact ⟨h _ false true false (by decide) (by decide),h _ true false false (by decide) (by decide),
    h _ false true true (by decide) (by decide),h _ true false true (by decide) (by decide),
    h _ true true true (by decide) (by decide),h _ true true false (by decide) (by decide)⟩

#print axioms paired_original_rows_are_physically_present501
#print axioms paired_independent_completion_is_exact_regardless_of_release_order_duplicates_or_unknown_owners501
#print axioms same_real_original_packet_requires_both_owners_in_every_release_list501
#print axioms noisy_release_lists_do_not_replace_either_owner_or_reorder_the_original_packet501

end Yulang.GeneralDeclarativeI65.I72.G06Scope498.Fixture500
