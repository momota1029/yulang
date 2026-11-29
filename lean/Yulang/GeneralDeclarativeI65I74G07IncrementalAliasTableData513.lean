import Yulang.GeneralDeclarativeI65I74G07IncrementalAliasEquivalence513

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508

def identityRawAliasTable513 (names : List Nat) : RawAliasRepresentativeTable513 :=
  ⟨names.map fun n => (n,n)⟩

structure LabelsStayInTheirRawSupport513 (names : List Nat) (t : RawAliasRepresentativeTable513) : Prop where
  keys : t.addresses.map Prod.fst = names
  values : ∀ p ∈ t.addresses, p.2 ∈ names

theorem identity_raw_alias_table_has_exactly_its_actual_names513 (names : List Nat) :
    LabelsStayInTheirRawSupport513 names (identityRawAliasTable513 names) := by
  constructor
  · simp [identityRawAliasTable513,List.map_map,Function.comp_def]
  · intro q inTable
    obtain ⟨_,present,rfl⟩ := List.mem_map.mp inTable
    exact present

theorem identity_raw_alias_table_lookup_is_the_original_name513 (names : List Nat) (n : Nat) :
    (identityRawAliasTable513 names).lookup n = n := by
  induction names with
  | nil => rfl
  | cons a rest ih =>
    by_cases same : n = a
    · subst a; simp [identityRawAliasTable513,RawAliasRepresentativeTable513.lookup]
    · have bit : (n == a) = false := beq_eq_false_iff_ne.mpr same
      simpa [identityRawAliasTable513,RawAliasRepresentativeTable513.lookup,List.lookup,bit] using ih

def mergeStoredAliasLabels513 (t : RawAliasRepresentativeTable513) (a b : Nat) :
    RawAliasRepresentativeTable513 :=
  let left := t.lookup a
  let right := t.lookup b
  ⟨t.addresses.map fun row => (row.1, if row.2 = left then right else row.2)⟩

private theorem old_lookup_value_for_a_known_key_exists513
    {names : List Nat} {t : RawAliasRepresentativeTable513}
    (exact : LabelsStayInTheirRawSupport513 names t) {n : Nat} (member : n ∈ names) :
    ∃ v, t.addresses.lookup n = some v := by
  have before : n ∈ t.addresses.map Prod.fst := exact.keys.symm ▸ member
  obtain ⟨row,inTable,equal⟩ := List.mem_map.mp before
  have yes : (t.addresses.lookup n).isSome :=
    List.lookup_isSome_iff.mpr ⟨row,inTable,beq_iff_eq.mpr equal.symm⟩
  exact Option.isSome_iff_exists.mp yes

theorem any_active_key_keeps_a_representative_inside_the_same_raw_pool513
    {names : List Nat} {t : RawAliasRepresentativeTable513}
    (exact : LabelsStayInTheirRawSupport513 names t) {n : Nat} (member : n ∈ names) :
    t.lookup n ∈ names := by
  obtain ⟨v,got⟩ := old_lookup_value_for_a_known_key_exists513 exact member
  obtain ⟨lead,rest,there,_⟩ := List.lookup_eq_some_iff.mp got
  have owned : (n,v) ∈ t.addresses := there ▸ List.mem_append_right lead List.mem_cons_self
  simpa [RawAliasRepresentativeTable513.lookup,got] using exact.values (n,v) owned

theorem merging_stored_alias_classes_keeps_the_address_pool_and_its_value_pool513
    {names : List Nat} {t : RawAliasRepresentativeTable513}
    (exact : LabelsStayInTheirRawSupport513 names t) (a b : Nat) (_atA : a ∈ names) (atB : b ∈ names) :
    LabelsStayInTheirRawSupport513 names (mergeStoredAliasLabels513 t a b) := by
  constructor
  · simpa [mergeStoredAliasLabels513,List.map_map,Function.comp_def] using exact.keys
  · intro q ofMerge
    obtain ⟨p,used,rfl⟩ := List.mem_map.mp ofMerge
    dsimp only
    split
    · exact any_active_key_keeps_a_representative_inside_the_same_raw_pool513 exact atB
    · exact exact.values p used

private theorem lookup_commutes_with_relabeling_all_values513
    (addresses : List (Nat × Nat)) (f : Nat → Nat) (n : Nat) :
    (addresses.map (fun kv => (kv.1,f kv.2))).lookup n = (addresses.lookup n).map f := by
  induction addresses with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨k,v⟩
    cases bit : n == k <;> simp [List.lookup,bit,ih]

theorem stored_merge_is_the_same_exact_mathematical_label_collapse513
    {names : List Nat} {t : RawAliasRepresentativeTable513}
    (exact : LabelsStayInTheirRawSupport513 names t) (a b : Nat) (inPool : a ∈ names) (n : Nat) :
    (mergeStoredAliasLabels513 t a b).lookup n = collapseAliasLabels513 t.lookup a b n := by
  change ((t.addresses.map (fun row => (row.1,if row.2 = t.lookup a then t.lookup b else row.2))).lookup n).getD n =
    collapseAliasLabels513 t.lookup a b n
  rw [lookup_commutes_with_relabeling_all_values513 t.addresses
    (fun v => if v = t.lookup a then t.lookup b else v) n]
  unfold collapseAliasLabels513
  cases found : t.addresses.lookup n with
  | some value =>
    have read : t.lookup n = value := by simp [RawAliasRepresentativeTable513.lookup,found]
    rw [read]
    rfl
  | none =>
    have outside : n ∉ names := by
      intro used
      obtain ⟨v,yes⟩ := old_lookup_value_for_a_known_key_exists513 exact used
      rw [found] at yes
      contradiction
    have neq : n ≠ t.lookup a := fun equal =>
      outside (equal.symm ▸ any_active_key_keeps_a_representative_inside_the_same_raw_pool513 exact inPool)
    have read : t.lookup n = n := by simp [RawAliasRepresentativeTable513.lookup,found]
    rw [read,ite_eq_right neq]
    rfl

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
