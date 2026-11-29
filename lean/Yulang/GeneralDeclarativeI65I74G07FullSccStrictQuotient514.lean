import Yulang.GeneralDeclarativeI65I74G07ExactSCCWorklist514

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open OpenTail414.FiniteClosure496 (Graph Contained Walk lookup run run_exact)

theorem class_bucketing_emits_one_address_row_per_input_name514 {Row : Type}
    (inspect : Nat → Row) (same : Row → Nat → Bool) (gas : Nat) (left : List Nat)
    (enough : left.length ≤ gas) :
    (bucketRepresentatives514 inspect same gas left).length = left.length := by
  have split (p : Nat → Bool) (names : List Nat) :
      (names.filter p).length + (names.filter fun n => !p n).length = names.length := by
    induction names with
    | nil => rfl
    | cons a rest ih =>
      cases bit : p a <;> simp [bit] <;> omega
  induction gas generalizing left with
  | zero =>
    have empty : left = [] := List.length_eq_zero_iff.mp (by omega)
    subst left
    rfl
  | succ gas ih =>
    cases left with
    | nil => rfl
    | cons a rest =>
      let p := same (inspect a)
      have tail : rest.length ≤ gas := by simp only [List.length_cons] at enough; omega
      have remaining := Nat.le_trans (List.length_filter_le (fun n => !p n) rest) tail
      change ( ((a :: rest.filter p).map fun x => (x,a)) ++
        bucketRepresentatives514 inspect same gas (rest.filter fun n => !p n)).length = _
      rw [List.length_append,List.length_map,ih _ remaining]
      simp only [List.length_cons]
      have t := split p rest
      omega

theorem the_full_scc_table_keeps_exactly_one_address_per_distinct_actual_name514
    (pool : List Nat) (edges : List (Nat × Nat)) :
    (fullSCCRepresentativeTable514 pool edges).addresses.length = pool.eraseDups.length :=
  class_bucketing_emits_one_address_row_per_input_name514 _ _ _ _ (Nat.le_refl _)

theorem every_scc_representative_is_in_the_same_original_component514
    (pool : List Nat) (edges : List (Nat × Nat)) (support : Contained (lookup edges) pool) (a : Nat) :
    sameDirectedClass513 (run pool (lookup edges)) a ((fullSCCRepresentativeTable514 pool edges).lookup a) = true := by
  let r := sameDirectedClass513 (run pool (lookup edges))
  let laws := strongly_connected_classes_of_the_strict_closure_are_an_equivalence514 pool edges support
  have result := full_SCC_labels_read_back_the_first_actual_member_or_the_original_inactive_name514 pool edges support a
  change r a ((fullSCCRepresentativeTable514 pool edges).lookup a) = true
  rw [result]
  by_cases inside : a ∈ pool
  · rw [ite_eq_left inside]
    change r a ((pool.eraseDups.find? fun p => r p a).getD a) = true
    cases e : pool.eraseDups.find? (fun p => r p a) with
    | none => exact laws.refl a
    | some p =>
      exact (laws.symm a p).trans (List.find?_some (p:=fun x => r x a) e)
  · rw [ite_eq_right inside]
    exact laws.refl a

theorem full_scc_label_equality_is_exactly_the_original_strong_component514
    (pool : List Nat) (edges : List (Nat × Nat)) (support : Contained (lookup edges) pool) (a b : Nat) :
    (fullSCCRepresentativeTable514 pool edges).lookup a = (fullSCCRepresentativeTable514 pool edges).lookup b ↔
      sameDirectedClass513 (run pool (lookup edges)) a b = true := by
  let g := run pool (lookup edges)
  let r := sameDirectedClass513 g
  let laws := strongly_connected_classes_of_the_strict_closure_are_an_equivalence514 pool edges support
  let reps := (fullSCCRepresentativeTable514 pool edges).lookup
  change reps a = reps b ↔ r a b = true
  constructor
  · intro eq
    have left := every_scc_representative_is_in_the_same_original_component514 pool edges support a
    have right := every_scc_representative_is_in_the_same_original_component514 pool edges support b
    change r a (reps a) = true at left
    change r b (reps b) = true at right
    exact laws.trans a (reps a) b left ((laws.symm (reps a) b).trans (eq.symm ▸ right))
  · intro together
    by_cases identical : a = b
    · subst b; rfl
    have mutualPaths := ((same_directed_class_is_equality_or_two_nonempty_walks513 g a b).mp together).resolve_left identical
    have inside := finite_nonempty_directed_closure_retains_both_actual_endpoints513 pool (lookup edges) support a b mutualPaths.1
    have eqPred : (fun k => r k a) = (fun k => r k b) := by
      funext k
      apply Bool.eq_iff_iff.mpr
      exact ⟨fun f => laws.trans k a b f together,
        fun f => laws.trans k b a f ((laws.symm b a).trans together)⟩
    have left := full_SCC_labels_read_back_the_first_actual_member_or_the_original_inactive_name514 pool edges support a
    have right := full_SCC_labels_read_back_the_first_actual_member_or_the_original_inactive_name514 pool edges support b
    rw [ite_eq_left inside.1] at left
    rw [ite_eq_left inside.2] at right
    have hasA : a ∈ pool.eraseDups := List.mem_eraseDups.mpr inside.1
    obtain ⟨p,found⟩ := Option.isSome_iff_exists.mp
      (List.find?_isSome.mpr ⟨a,hasA,laws.refl a⟩ :
        (pool.eraseDups.find? (fun k => r k a)).isSome)
    have foundB : pool.eraseDups.find? (fun k => r k b) = some p := by
      rw [← eqPred]
      exact found
    change reps a = ((pool.eraseDups.find? fun k => r k a)).getD a at left
    change reps b = ((pool.eraseDups.find? fun k => r k b)).getD b at right
    rw [left,right,found,foundB]
    rfl

theorem full_SCC_labels_have_actual_original_bridges514
    (pool : List Nat) (edges : List (Nat × Nat)) (support : Contained (lookup edges) pool) :
    WalkSoundClasses513 (fullSCCRepresentativeTable514 pool edges).lookup (lookup edges) := by
  intro a b same
  have key := (full_scc_label_equality_is_exactly_the_original_strong_component514 pool edges support a b).mp same
  rcases (same_directed_class_is_equality_or_two_nonempty_walks513 _ _ _).mp key with eq|h
  · exact .inl eq
  · exact .inr ((run_exact support a b).mp h.1)

def fullSccDirectedQuotient514 (pool : List Nat) (edges : List (Nat × Nat)) : DirectedClassTable513 :=
  let labels := fullSCCRepresentativeTable514 pool edges
  let classes := (pool.map labels.lookup).eraseDups
  let newEdges := renameDirectedSeeds513 labels.lookup edges
  ⟨labels,classes,materializeClosedPairs512 classes (lookup newEdges)⟩

theorem strict_closure_after_full_scc_quotienting_reads_every_original_pair514
    (pool : List Nat) (edges : List (Nat × Nat)) (support : Contained (lookup edges) pool) :
    (fullSccDirectedQuotient514 pool edges).read = run pool (lookup edges) := by
  change (fun a b => lookup (materializeClosedPairs512
    ((pool.map (fullSCCRepresentativeTable514 pool edges).lookup).eraseDups)
    (lookup (renameDirectedSeeds513 (fullSCCRepresentativeTable514 pool edges).lookup edges)))
    ((fullSCCRepresentativeTable514 pool edges).lookup a)
    ((fullSCCRepresentativeTable514 pool edges).lookup b)) = _
  rw [materializing_then_reading_expected_pair_data_is_exactly_the_old_closure512]
  exact closing_only_the_quotient_preserves_the_original_strict_closure_for_every_pair513 pool _ edges support
    (full_SCC_labels_have_actual_original_bridges514 pool edges support)

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
