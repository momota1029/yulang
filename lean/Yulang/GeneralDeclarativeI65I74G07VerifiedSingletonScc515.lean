import Yulang.GeneralDeclarativeI65I74G07IndexedSharedC415Packet515

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open OpenTail414.FiniteClosure496 (Graph Contained Walk lookup run run_exact)

def potentialAcceptsStrictEdges515 (rank : Nat → Nat) (edges : List (Nat × Nat)) : Bool :=
  edges.all fun p => (p.1 == p.2) || decide (rank p.1 < rank p.2)

theorem accepted_potential_is_strict_between_distinct_walk_endpoints515
    (rank : Nat → Nat) (edges : List (Nat × Nat))
    (valid : potentialAcceptsStrictEdges515 rank edges = true) {a b : Nat}
    (path : Walk (lookup edges) a b) : a = b ∨ rank a < rank b := by
  have every := List.all_eq_true.mp valid
  induction path with
  | @step a b bit =>
    have witnessed : (a,b) ∈ edges := List.contains_iff_mem.mp bit
    simpa only [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] using every (a,b) witnessed
  | along _ _ ih₁ ih₂ =>
    rcases ih₁ with rfl | h <;> rcases ih₂ with rfl | k
    · exact .inl rfl
    · exact .inr k
    · exact .inr h
    · exact .inr (Nat.lt_trans h k)

theorem checked_potential_makes_every_original_strong_class_singleton515
    (pool : List Nat) (edges : List (Nat × Nat)) (support : Contained (lookup edges) pool)
    (rank : Nat → Nat) (certificate : potentialAcceptsStrictEdges515 rank edges = true) (a b : Nat) :
    sameDirectedClass513 (run pool (lookup edges)) a b = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,same_directed_class_is_equality_or_two_nonempty_walks513,run_exact support,run_exact support]
  constructor
  · rintro (rfl | ⟨fw,bw⟩)
    · rfl
    · rcases accepted_potential_is_strict_between_distinct_walk_endpoints515 rank edges certificate fw with h | h
      · exact h
      · rcases accepted_potential_is_strict_between_distinct_walk_endpoints515 rank edges certificate bw with h' | h'
        · exact h'.symm
        · exact False.elim (Nat.lt_asymm h h')
  · exact Or.inl

theorem distinct_bucket_keys_with_only_self_membership_preserve_every_written_position515
    (nodes : List Nat) (unique : nodes.Nodup) (gas : Nat) (enough : nodes.length ≤ gas) :
    bucketRepresentatives514 id (fun a b => a == b) gas nodes = nodes.map fun a => (a,a) := by
  induction gas generalizing nodes with
  | zero =>
    have empty : nodes = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero enough)
    subst nodes
    rfl
  | succ gas ih =>
    cases nodes with
    | nil => rfl
    | cons a rest =>
      have absent := (List.nodup_cons.mp unique).1
      have clean := (List.nodup_cons.mp unique).2
      have upper : rest.length ≤ gas := by simpa only [List.length_cons,Nat.succ_le_succ_iff] using enough
      have skip : rest.filter (fun b => a == b) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro b hb
        have ne : a ≠ b := fun h => absent (h.symm ▸ hb)
        simp [beq_eq_false_iff_ne.mpr ne]
      have all : rest.filter (fun b => !(a == b)) = rest := by
        apply List.filter_eq_self.mpr
        intro b hb
        have ne : a ≠ b := fun h => absent (h.symm ▸ hb)
        simp [beq_eq_false_iff_ne.mpr ne]
      simp only [bucketRepresentatives514,id_eq,skip,all,List.map_cons,List.map_nil,
        List.cons_append,List.nil_append,ih rest clean upper]

def singletonRepresentativeTable515 (pool : List Nat) : RawAliasRepresentativeTable513 :=
  ⟨pool.eraseDups.map fun a => (a,a)⟩

theorem checked_singleton_SCC_is_the_entire_original_address_table515
    (pool : List Nat) (edges : List (Nat × Nat)) (support : Contained (lookup edges) pool)
    (rank : Nat → Nat) (certificate : potentialAcceptsStrictEdges515 rank edges = true) :
    singletonRepresentativeTable515 pool = fullSCCRepresentativeTable514 pool edges := by
  let names := pool.eraseDups
  let row := worklistSCCRow514 names.length (collectLiteralNeighbors514 edges)
      (collectLiteralNeighbors514 (reversedStrictSeed514 edges))
  have bit (a b : Nat) : (a == b) = (row a).bit b := by
    exact ((two_indexed_worklists_test_the_exact_original_strong_component514 pool edges support a b).trans
      (checked_potential_makes_every_original_strong_class_singleton515 pool edges support rank certificate a b)).symm
  unfold singletonRepresentativeTable515 fullSCCRepresentativeTable514
  dsimp only
  apply congrArg RawAliasRepresentativeTable513.mk
  rw [← distinct_bucket_keys_with_only_self_membership_preserve_every_written_position515 names
    (erase_dups_rank_order_has_no_repeated_position515 _) names.length (Nat.le_refl _)]
  exact class_buckets_preserve_the_entire_ordered_address_list_if_the_pivot_bits_agree515
    id row (fun a b => a == b) SCCRow514.bit bit names.length names

inductive PostorderItem515 where
  | enter : Nat → PostorderItem515
  | leave : Nat → PostorderItem515

/-- Search only for a candidate ordering. Correctness comes from verifying all original edges. -/
def potentialOrderCandidate515 (adj : DirectedAdjacencyIndex514) :
    Nat → Std.TreeMap Nat Unit → List PostorderItem515 → List Nat → List Nat
  | 0,_,_,out => out
  | _+1,_,[],out => out
  | gas+1,seen,.enter x :: rest,out =>
    if (seen[x]?).isSome then potentialOrderCandidate515 adj gas seen rest out
    else potentialOrderCandidate515 adj gas (seen.insert x ())
      (((adj.getD x []).map PostorderItem515.enter) ++ (.leave x :: rest)) out
  | gas+1,seen,.leave x :: rest,out => potentialOrderCandidate515 adj gas seen rest (x :: out)

def guessPotential515 (pool : List Nat) (edges : List (Nat × Nat)) : Nat → Nat :=
  let nodes := pool.eraseDups
  let order := potentialOrderCandidate515 (collectLiteralNeighbors514 edges)
    (edges.length + 2 * nodes.length + 1) {} (nodes.map PostorderItem515.enter) []
  let rank := indexStableNatAssociation514 order.zipIdx
  fun x => rank.getD x 0

def checkedPivotRepresentativeTable515 (pool : List Nat) (edges : List (Nat × Nat)) :
    RawAliasRepresentativeTable513 :=
  let rank := guessPotential515 pool edges
  if potentialAcceptsStrictEdges515 rank edges then singletonRepresentativeTable515 pool
  else fullIndexedSccRepresentativeTable515 pool edges

theorem verified_acyclic_shortcut_has_an_exact_general_SCC_fallback515
    (pool : List Nat) (edges : List (Nat × Nat)) (support : Contained (lookup edges) pool) :
    checkedPivotRepresentativeTable515 pool edges = fullSCCRepresentativeTable514 pool edges := by
  unfold checkedPivotRepresentativeTable515
  dsimp only
  split
  · exact checked_singleton_SCC_is_the_entire_original_address_table515 pool edges support _ ‹_›
  · exact indexing_SCC_pivots_preserves_even_the_original_ordered_representative_table515 _ _

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
