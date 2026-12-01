import Yulang.GeneralDeclarativeI65I74G07RawAliasSupport513

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open OpenTail414 (rawAliasGraph496 raw_alias_graph_exact496)
open GeneralDeclarativeLowerKnown321 (alias_refl alias_symm)

def chooseOriginalAliasRepresentative513 (pool : List Nat) (linked : Nat → Nat → Bool) (n : Nat) :=
  (pool.find? (linked n)).getD n

def originalAliasRepresentative513 (s : Raw511) (n : Nat) : Nat :=
  chooseOriginalAliasRepresentative513 (rawAliasActualNames513 s) (rawAliasGraph496 s) n

theorem each_chosen_raw_representative_is_old_equivalent_to_its_original_name513
    (s : Raw511) (n : Nat) :
    GeneralDeclarativeLowerKnown321.Alias s n (originalAliasRepresentative513 s n) := by
  unfold originalAliasRepresentative513 chooseOriginalAliasRepresentative513
  cases hit : (rawAliasActualNames513 s).find? (rawAliasGraph496 s n) with
  | none => exact alias_refl _
  | some x =>
    exact (raw_alias_graph_exact496 s n x).mp (List.find?_some (p:=rawAliasGraph496 s n) hit)

theorem outside_actual_raw_alias_support_the_original_name_is_its_own_representative513
    (s : Raw511) (n : Nat) (outside : n ∉ rawAliasActualNames513 s) :
    originalAliasRepresentative513 s n = n := by
  have all : (rawAliasActualNames513 s).find? (rawAliasGraph496 s n) = none := by
    apply List.find?_eq_none.mpr
    intro r used yes
    have apart : n ≠ r := fun eq => outside (eq.symm ▸ used)
    exact outside (genuinely_distinct_raw_aliases_both_occur_in_the_actual_finite_alias_pool513 s n r apart yes).1
  simp [originalAliasRepresentative513,chooseOriginalAliasRepresentative513,all]

theorem two_raw_names_alias_iff_their_original_representatives_agree513
    (s : Raw511) (a b : Nat) :
    GeneralDeclarativeLowerKnown321.Alias s a b ↔
      originalAliasRepresentative513 s a = originalAliasRepresentative513 s b := by
  constructor
  · intro same
    by_cases eq : a = b
    · subst b; rfl
    · have supports := genuinely_distinct_raw_aliases_both_occur_in_the_actual_finite_alias_pool513
        s a b eq ((raw_alias_graph_exact496 s a b).mpr same)
      have hit := List.find?_isSome.mpr
        ⟨a,supports.1,(raw_alias_graph_exact496 s a a).mpr (alias_refl _)⟩
      obtain ⟨r,got⟩ := Option.isSome_iff_exists.mp hit
      have predicates := two_actual_raw_aliases_agree_on_every_pool_alias_test513 s a b same
      have gotB : (rawAliasActualNames513 s).find? (rawAliasGraph496 s b) = some r := by
        rw [← predicates]
        exact got
      unfold originalAliasRepresentative513 chooseOriginalAliasRepresentative513
      rw [got,gotB]
      rfl

  · intro same
    exact .trans (each_chosen_raw_representative_is_old_equivalent_to_its_original_name513 s a)
      (same.symm ▸ alias_symm (each_chosen_raw_representative_is_old_equivalent_to_its_original_name513 s b))

structure RawAliasRepresentativeTable513 where
  addresses : List (Nat × Nat)

def materializedRawAliasRepresentativeTable513 (s : Raw511) : RawAliasRepresentativeTable513 :=
  let pool := rawAliasActualNames513 s
  let pairs := materializedOriginalRawAliasPairs512 s
  ⟨pool.map fun n => (n,chooseOriginalAliasRepresentative513 pool (readOriginalRawAliases512 pairs) n)⟩

def RawAliasRepresentativeTable513.lookup (data : RawAliasRepresentativeTable513) (n : Nat) : Nat :=
  (data.addresses.lookup n).getD n

private theorem lookup_on_encoded_actual_names513 (ls : List Nat) (f : Nat → Nat) (n : Nat) :
    (ls.map fun key => (key,f key)).lookup n = if n ∈ ls then some (f n) else none := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    by_cases equal : n = x
    · subst x
      simp
    · have different : (n == x) = false := beq_eq_false_iff_ne.mpr equal
      simp [List.lookup,different,equal,ih]

theorem the_stored_alias_representative_reads_the_exact_original_representative513
    (s : Raw511) (n : Nat) :
    (materializedRawAliasRepresentativeTable513 s).lookup n = originalAliasRepresentative513 s n := by
  unfold RawAliasRepresentativeTable513.lookup
  dsimp only [materializedRawAliasRepresentativeTable513]
  rw [materialized_original_raw_aliases_are_not_the_mixed_aliases_but_the_old_raw_view512,lookup_on_encoded_actual_names513]
  by_cases inside : n ∈ rawAliasActualNames513 s
  · simp [inside,originalAliasRepresentative513]
  · simp [inside,outside_actual_raw_alias_support_the_original_name_is_its_own_representative513 s n inside]

def rawAliasRepresentativeBit513 (data : RawAliasRepresentativeTable513) (a b : Nat) : Bool :=
  data.lookup a == data.lookup b

theorem the_linear_representative_table_reads_exactly_the_old_original_raw_aliases513 (s : Raw511) :
    rawAliasRepresentativeBit513 (materializedRawAliasRepresentativeTable513 s) = rawAliasGraph496 s := by
  funext a b
  apply Bool.eq_iff_iff.mpr
  rw [rawAliasRepresentativeBit513,beq_iff_eq,the_stored_alias_representative_reads_the_exact_original_representative513,
    the_stored_alias_representative_reads_the_exact_original_representative513,raw_alias_graph_exact496]
  exact (two_raw_names_alias_iff_their_original_representatives_agree513 s a b).symm

theorem the_returned_raw_alias_table_has_exactly_one_address_pair_per_actual_name513
    (s : Raw511) :
    (materializedRawAliasRepresentativeTable513 s).addresses.length = (rawAliasActualNames513 s).length := by
  simp [materializedRawAliasRepresentativeTable513]

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
