import Yulang.GeneralDeclarativeI65I74G07FullSccStrictQuotient514

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open OpenTail414.FiniteClosure496 (Graph Contained Walk lookup run)

def cachedStrictReachRows514 (pool : List Nat) (edges : List (Nat × Nat)) : List (Nat × List Nat) :=
  let capacity := pool.eraseDups.length
  let tab := collectLiteralNeighbors514 edges
  pool.map fun a => (a,(indexedStrictWorklist514 capacity tab a).filterMap id)

def strictReadCachedRows514 (rows : List (Nat × List Nat)) : Graph :=
  fun a b => ((rows.lookup a).getD []).contains b

private theorem mapped_row_lookup514 {B : Type} (keys : List Nat) (row : Nat → B) (a : Nat) :
    (keys.map fun k => (k,row k)).lookup a = if a ∈ keys then some (row a) else none := by
  induction keys with
  | nil => rfl
  | cons x rest ih =>
    by_cases same : a = x
    · subst x
      simp
    · simp [List.lookup,beq_eq_false_iff_ne.mpr same,same,ih]

theorem cached_outgoing_reach_rows_preserve_the_strict_old_closure514
    (pool : List Nat) (edges : List (Nat × Nat)) (support : Contained (lookup edges) pool) :
    strictReadCachedRows514 (cachedStrictReachRows514 pool edges) = run pool (lookup edges) := by
  funext a b
  have strict : indexedDirectedWalks514 pool edges a b = run pool (lookup edges) a b :=
    congrFun (congrFun (indexed_worklist_preserves_every_strict_original_directed_query514 pool edges support) a) b
  unfold strictReadCachedRows514 cachedStrictReachRows514
  rw [mapped_row_lookup514]
  by_cases inside : a ∈ pool
  · rw [ite_eq_left inside]
    simp only [Option.getD_some]
    apply Bool.eq_iff_iff.mpr
    rw [List.contains_iff_mem,List.mem_filterMap,← strict,indexedDirectedWalks514,List.contains_iff_mem]
    constructor
    · rintro ⟨v,hit,eq⟩
      simpa only [show v = some b from eq] using hit
    · intro hit
      exact ⟨some b,hit,rfl⟩
  · rw [ite_eq_right inside]
    simp only [Option.getD_none,List.contains_nil]
    cases e : run pool (lookup edges) a b with
    | false => rfl
    | true =>
      exact False.elim (inside
        ((finite_nonempty_directed_closure_retains_both_actual_endpoints513 pool (lookup edges) support) a b e).1)

structure SccDirectedReachRows514 where
  labels : RawAliasRepresentativeTable513
  classKeys : List Nat
  rows : List (Nat × List Nat)

def fullSCCCachedStrictRows514 (pool : List Nat) (edges : List (Nat × Nat)) : SccDirectedReachRows514 :=
  let labels := fullSCCRepresentativeTable514 pool edges
  let classes := (pool.map labels.lookup).eraseDups
  let newEdges := renameDirectedSeeds513 labels.lookup edges
  ⟨labels,classes,cachedStrictReachRows514 classes newEdges⟩

def SccDirectedReachRows514.read (data : SccDirectedReachRows514) : Graph :=
  fun a b => strictReadCachedRows514 data.rows (data.labels.lookup a) (data.labels.lookup b)

theorem full_scc_cached_reach_rows_keep_every_original_directed_bit514
    (pool : List Nat) (edges : List (Nat × Nat)) (support : Contained (lookup edges) pool) :
    (fullSCCCachedStrictRows514 pool edges).read = run pool (lookup edges) := by
  let f := (fullSCCRepresentativeTable514 pool edges).lookup
  have supported : Contained (lookup (renameDirectedSeeds513 f edges)) ((pool.map f).eraseDups) :=
    quotient_directed_seed_edges_stay_in_the_mapped_finite_support513 pool f edges support
  change (fun a b => strictReadCachedRows514
    (cachedStrictReachRows514 ((pool.map f).eraseDups) (renameDirectedSeeds513 f edges)) (f a) (f b)) = _
  rw [cached_outgoing_reach_rows_preserve_the_strict_old_closure514 _ _ supported]
  exact closing_only_the_quotient_preserves_the_original_strict_closure_for_every_pair513 pool f edges support
    (full_SCC_labels_have_actual_original_bridges514 pool edges support)

theorem reached_row_cache_keeps_one_key_per_distinct_supplied_class514
    (pool : List Nat) (edges : List (Nat × Nat)) :
    (fullSCCCachedStrictRows514 pool edges).rows.length = (fullSCCCachedStrictRows514 pool edges).classKeys.length := by
  simp [fullSCCCachedStrictRows514,cachedStrictReachRows514]

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
