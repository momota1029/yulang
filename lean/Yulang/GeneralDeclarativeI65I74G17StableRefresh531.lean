import Yulang.GeneralDeclarativeI65I74G17OriginalWhere531

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.ExactUnfinished531
open OpenTail414 (checkRawDemandCycle496)

structure SamePhysicalSupport531 (first later : SupportWire531) : Prop where
  originalAddresses : first.cells.map Cell531.site = later.cells.map Cell531.site
  originalEdges : first.edges = later.edges

theorem fixed_physical_sites_keep_all_dependency_stages531 {first later : SupportWire531}
    (same : SamePhysicalSupport531 first later) :
    first.table.sites = later.table.sites ∧ first.table.edge = later.table.edge := by
  have sizes := congrArg List.length same.originalAddresses
  simp only [List.length_map] at sizes
  refine ⟨congrArg List.range sizes,?_⟩
  funext i j
  change decide (i < first.cells.length ∧ j < first.cells.length ∧ (i,j) ∈ first.edges) =
    decide (i < later.cells.length ∧ j < later.cells.length ∧ (i,j) ∈ later.edges)
  rw [sizes,same.originalEdges]

theorem same_ordinal_graph_does_not_recompute_a_different_source_path531 {first later : SupportWire531}
    (same : SamePhysicalSupport531 first later) (i j : Nat) :
    Path531 first.table i j ↔ Path531 later.table i j := by
  unfold Path531
  rw [(fixed_physical_sites_keep_all_dependency_stages531 same).2]

structure IndependentRefresh531 (first later : SupportWire531) : Prop extends SamePhysicalSupport531 first later where
  preservedAuthored : ∀ i, first.atMark i .authored = true → later.atMark i .authored = true
  preservedCompleted : ∀ i, first.atMark i .completed = true → later.atMark i .completed = true

theorem learning_independent_support_keeps_prior_good_original_receipts531
    {first later : SupportWire531} (update : IndependentRefresh531 first later) (r : Nat) :
    Independent531 first.table r → Independent531 later.table r := by
  have same := fixed_physical_sites_keep_all_dependency_stages531 update.toSamePhysicalSupport531
  rintro (⟨v,site,path,mark⟩ | ⟨v,site,path,mark⟩)
  · exact .inl ⟨v,same.1 ▸ site,(same_ordinal_graph_does_not_recompute_a_different_source_path531
      update.toSamePhysicalSupport531 r v).mp path,update.preservedAuthored v mark⟩
  · exact .inr ⟨v,same.1 ▸ site,(same_ordinal_graph_does_not_recompute_a_different_source_path531
      update.toSamePhysicalSupport531 r v).mp path,update.preservedCompleted v mark⟩

theorem refreshing_independent_receipts_after_raw_safety_only_reopens531
    {s t : State} (q : Request) {first later : SupportWire531} (r : Nat)
    (rawSame : s.core.current.ordinary = t.core.current.ordinary)
    (update : IndependentRefresh531 first later) :
    rawPending531 s q first.table r = .reopenHead →
      rawPending531 t q later.table r = .reopenHead := by
  intro known
  obtain ⟨safe,read⟩ := (independent_receipt_reopens_only_after_raw_safety531 ..).mp known
  apply (independent_receipt_reopens_only_after_raw_safety531 ..).mpr
  exact ⟨fun changed => safe ((independently_reading_the_same_ordinary_graph_does_not_create_a_root_cycle531
    q rawSame).mpr changed),learning_independent_support_keeps_prior_good_original_receipts531 update _ read⟩

theorem withholding_the_same_pending_root_cannot_overrule_new_independent_input531
    {s t : State} (q : Request)
    {first later : SupportWire531} (r : Nat)
    (rawSame : s.core.current.ordinary = t.core.current.ordinary)
    (old : rawPending531 s q first.table r = .genuinePending)
    (fresh : Independent531 later.table r) :
    rawPending531 t q later.table r = .reopenHead ∧
    (exactReport531 t q later r).shape = none := by
  have oldSafe := ((raw_safe_genuine_pending_is_not_a_missing_head_observation531 ..).mp old).1
  have safe : ¬ RootCycle t q := fun bad =>
    oldSafe ((independently_reading_the_same_ordinary_graph_does_not_create_a_root_cycle531 q rawSame).mpr bad)
  have openHead := (independent_receipt_reopens_only_after_raw_safety531 ..).mpr ⟨safe,fresh⟩
  exact ⟨openHead,by simp [exactReport531,openHead]⟩

end Yulang.GeneralDeclarativeI65.I72.ExactUnfinished531
