import Yulang.GeneralDeclarativeI65I74G07MemoizedRankC415Packet514
import Std.Data.TreeMap.Lemmas

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open OpenTail414.FiniteClosure496 (Graph)

def indexStableNatAssociation514 {A : Type} : List (Nat × A) → Std.TreeMap Nat A
  | [] => {}
  | row::tail => (indexStableNatAssociation514 tail).insert row.1 row.2

theorem tree_index_reads_the_same_first_original_association_even_with_repeats514 {A : Type}
    (rows : List (Nat × A)) (n : Nat) :
    (indexStableNatAssociation514 rows)[n]? = rows.lookup n := by
  induction rows with
  | nil => simp [indexStableNatAssociation514]
  | cons row rest ih =>
    rcases row with ⟨a,r⟩
    rw [indexStableNatAssociation514,Std.TreeMap.getElem?_insert]
    by_cases same : n = a
    · subst a
      simp [List.lookup]
    · simp [List.lookup,ih,beq_eq_false_iff_ne.mpr same,Ne.symm same]

def indexedAliasAddressLookup514 (tab : Std.TreeMap Nat Nat) (n : Nat) : Nat :=
  tab[n]?.getD n

theorem indexed_alias_address_lookup_keeps_the_old_inactive_and_active_value514
    (table : RawAliasRepresentativeTable513) :
    indexedAliasAddressLookup514 (indexStableNatAssociation514 table.addresses) = table.lookup := by
  funext a
  simp only [indexedAliasAddressLookup514,RawAliasRepresentativeTable513.lookup,
    tree_index_reads_the_same_first_original_association_even_with_repeats514]

def indexReachedTargets514 (xs : List Nat) : Std.TreeMap Nat Unit :=
  indexStableNatAssociation514 (xs.map fun x => (x,()))

theorem an_indexed_target_is_present_exactly_when_it_was_actually_listed514
    (xs : List Nat) (b : Nat) : ((indexReachedTargets514 xs)[b]?).isSome = xs.contains b := by
  apply Bool.eq_iff_iff.mpr
  unfold indexReachedTargets514
  rw [tree_index_reads_the_same_first_original_association_even_with_repeats514,List.lookup_isSome_iff,
    List.contains_iff_mem]
  constructor
  · rintro ⟨⟨k,_⟩,found,eq⟩
    obtain ⟨n,hit,coincident⟩ := List.mem_map.mp found
    have same : n = k := congrArg Prod.fst coincident
    have target : b = k := beq_iff_eq.mp eq
    rw [target,← same]
    exact hit
  · intro found
    exact ⟨(b,()),List.mem_map.mpr ⟨b,found,rfl⟩,beq_self_eq_true _⟩

def indexedStrictTargetsBySource514 (rows : List (Nat × List Nat)) : Std.TreeMap Nat (Std.TreeMap Nat Unit) :=
  indexStableNatAssociation514 (rows.map fun p => (p.1,indexReachedTargets514 p.2))

private theorem index_of_row_lookup_commutes_with_mapped_values514 {A B : Type}
    (rows : List (Nat × A)) (f : A → B) (a : Nat) :
    (rows.map fun p => (p.1,f p.2)).lookup a = (rows.lookup a).map f := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    rcases row with ⟨q,k⟩
    by_cases same : a = q
    · subst q; simp [List.lookup]
    · simp [List.lookup,beq_eq_false_iff_ne.mpr same,ih]

def indexedStrictReach514 (tab : Std.TreeMap Nat (Std.TreeMap Nat Unit)) : Graph :=
  fun a b => ((tab[a]?.getD {})[b]?).isSome

theorem the_indexed_row_and_target_bits_read_exactly_the_same_strict_cache514 (rows : List (Nat × List Nat)) :
    indexedStrictReach514 (indexedStrictTargetsBySource514 rows) = strictReadCachedRows514 rows := by
  funext a b
  unfold indexedStrictReach514 indexedStrictTargetsBySource514 strictReadCachedRows514
  rw [tree_index_reads_the_same_first_original_association_even_with_repeats514,
    index_of_row_lookup_commutes_with_mapped_values514]
  cases e : rows.lookup a with
  | none => simp
  | some ns =>
    simp only [Option.map_some,Option.getD_some,
      an_indexed_target_is_present_exactly_when_it_was_actually_listed514]

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
