import Yulang.GeneralDeclarativeI65I74SurfaceA2S4Sound601

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S4
open SurfaceA2Goal594
open SurfaceA1Goal570 (key listKey labelKey returned rhsType receiverType itemType)
open CommonNominalFullCarrier (nominal Ty Subtype Equivalent subtype_trans)
open GeneralNominalCommonBridge (Assignment)
open GeneralNominalCenteredHeadMatPatternSemantics (eqv_refl eqv_symm eqv_trans record_congr)
open GeneralNominalCenteredHeadMatCompilerSemantics (nominal_congr)
local notation "recTy" => CommonNominalFullCarrier.record

theorem original_return_can_parameterize_its_whole_regular_recipe
    {f : File} {q : Nat} {c : Call} {s : Scheme}
    (pre : S2.ExactPrefix f q c s.originalPrefix) {m : Assignment}
    (fit : GeneralDeclarativeHead320.Models (raw s) m)
    {i r} (orig : OriginRec f i r) :
    Equivalent (returnAt m i r) (m (returned i)).1 :=
  closePositive_retracts_an_original_postfixed_parameter (labelKey r.field)
    (original_model_returns_a_postfixed_record_not_an_assumed_equality pre fit orig)

theorem instantiated_item_and_original_item_are_equivalent
    {f : File} {q : Nat} {c : Call} {s : Scheme}
    (pre : S2.ExactPrefix f q c s.originalPrefix) (item : ExactItemRead f q c s.item)
    {m : Assignment} (fit : GeneralDeclarativeHead320.Models (raw s) m) :
    Equivalent (instantiate s m (itemType q)).1 (m (itemType q)).1 := by
  have read := instantiate_item_reads_the_own_recipe s m
  rw [pre.1] at read
  rw [read]
  cases ci : s.item with
  | named i n t =>
    rw [ci] at item
    exact eqv_symm (original_model_named_item_uses_its_ordinary_written_equation pre fit item)
  | recursive i r =>
    rw [ci] at item
    exact eqv_trans (original_return_can_parameterize_its_whole_regular_recipe pre fit item.1)
      (original_model_recursive_item_and_return_remain_correlated pre fit item)

theorem instantiated_receiver_preserves_invariant_argument_correlation
    {f : File} {q : Nat} {c : Call} {s : Scheme}
    (pre : S2.ExactPrefix f q c s.originalPrefix) (item : ExactItemRead f q c s.item)
    {m : Assignment} (fit : GeneralDeclarativeHead320.Models (raw s) m) :
    Equivalent (instantiate s m (receiverType q)).1 (m (receiverType q)).1 := by
  have itemEq := instantiated_item_and_original_item_are_equivalent pre item fit
  have itemRead := instantiate_item_reads_the_own_recipe s m
  have read := instantiate_receiver_reads_the_same_item s m
  rw [pre.1] at itemRead read
  have nominalEq := nominal_congr listKey (.cons itemEq .nil)
  rw [read,←itemRead]
  exact eqv_trans nominalEq (eqv_symm (original_model_handles_receiver_and_item_together pre fit))

private theorem rhs_parameter_retraction
    {f : File} {q : Nat} {c : Call} {s : Scheme}
    (pre : S2.ExactPrefix f q c s.originalPrefix)
    (roster : ∀ i r, (i,r) ∈ s.recs ↔ OriginRec f i r)
    {m : Assignment} (fit : GeneralDeclarativeHead320.Models (raw s) m)
    {i r} (orig : OriginRec f i r) :
    Equivalent (instantiate s m (rhsType i)).1 (m (rhsType i)).1 := by
  rw [instantiate_rhs_uses_own_return_before_writes m roster orig]
  have con := record_congr (labelKey r.field)
    (original_return_can_parameterize_its_whole_regular_recipe pre fit orig)
    (eqv_refl .emptyRecord)
  exact eqv_trans con (eqv_symm (original_model_checks_written_record_before_the_return_bound pre fit orig).1)

theorem retraction_preserves_the_entire_original_assignment_jointly
    {f : File} {q : Nat} {c : Call} {s : Scheme}
    (pre : S2.ExactPrefix f q c s.originalPrefix)
    (roster : ∀ i r, (i,r) ∈ s.recs ↔ OriginRec f i r)
    (item : ExactItemRead f q c s.item)
    {m : Assignment} (fit : GeneralDeclarativeHead320.Models (raw s) m) :
    JointSame (instantiate s m) m := by
  intro k
  refine ⟨?_,rfl⟩
  by_cases receiver : k = receiverType q
  · subst k
    exact instantiated_receiver_preserves_invariant_argument_correlation pre item fit
  by_cases onItem : k = itemType q
  · subst k
    exact instantiated_item_and_original_item_are_equivalent pre item fit
  cases hit : s.recs.find? (fun ir => ir.1 == k / 4) with
  | none =>
    change Equivalent (instantiateValue s m k) (m k).1
    simp only [instantiateValue,pre.1,receiver,onItem,ite_false,hit]
    exact eqv_refl _
  | some pair =>
    rcases pair with ⟨i,r⟩
    have key := List.find?_some hit
    have index : i = k / 4 := beq_iff_eq.mp key
    have written := (roster i r).mp (List.mem_of_find?_eq_some hit)
    by_cases ret : k % 4 = 0
    · have whereAt : k = returned i := by simp only [returned]; omega
      rw [whereAt,instantiate_return_finds_own_original_recipe m roster written]
      exact original_return_can_parameterize_its_whole_regular_recipe pre fit written
    by_cases rhs : k % 4 = 1
    · have whereAt : k = rhsType i := by simp only [rhsType]; omega
      rw [whereAt]
      exact rhs_parameter_retraction pre roster fit written
    change Equivalent (instantiateValue s m k) (m k).1
    simp [instantiateValue,pre.1,receiver,onItem,hit,ret,rhs]
    exact eqv_refl _

theorem bottom_instantiation_reads_the_canonical_item
    {f : File} {q : Nat} {c : Call} {s : Scheme}
    (pre : S2.ExactPrefix f q c s.originalPrefix) :
    Equivalent (instantiate s bottomParams (itemType q)).1 (leastItem s.item) := by
  have u := instantiate_item_reads_the_own_recipe s bottomParams
  rw [pre.1] at u
  rw [u]
  cases s.item with
  | named i n t => exact eqv_refl _
  | recursive i r => exact closePositive_bottom_is_the_canonical_self_record _

theorem bottom_item_is_least_without_ordering_the_whole_receiver
    {f : File} {q : Nat} {c : Call} {s : Scheme}
    (pre : S2.ExactPrefix f q c s.originalPrefix)
    (item : ExactItemRead f q c s.item) {m : Assignment}
    (fit : GeneralDeclarativeHead320.Models (raw s) m) :
    Subtype (instantiate s bottomParams (itemType q)).1 (m (itemType q)).1 := by
  apply subtype_trans (bottom_instantiation_reads_the_canonical_item pre).1
  cases ci : s.item with
  | named i n t =>
    rw [ci] at item
    exact (original_model_named_item_uses_its_ordinary_written_equation pre fit item).2
  | recursive i r =>
    rw [ci] at item
    exact subtype_trans (selfRecord_below_every_postfixed_type _
      (original_model_returns_a_postfixed_record_not_an_assumed_equality pre fit item.1))
      (original_model_recursive_item_and_return_remain_correlated pre fit item).1

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S4
