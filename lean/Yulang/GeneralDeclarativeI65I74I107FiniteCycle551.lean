import Yulang.GeneralDeclarativeI65I74I107QuotientCover551
import Init.Omega

namespace Yulang.I107FixedGoals550
open CommonDeclaredNominalInspection (Registry)
open CommonRecursiveNominalIntervals (Endpoint)

inductive FinTrail551 {n : Nat} (edge : Fin n → Fin n → Bool) :
    List (Fin n) → Fin n → Fin n → Prop where
  | nil (i) : FinTrail551 edge [] i i
  | cons {i j z tail} : edge i j = true → FinTrail551 edge tail j z →
      FinTrail551 edge (i :: tail) i z

theorem finite_walk_has_exact_source_trail551
    {n : Nat} {edge : Fin n → Fin n → Bool} {length i j}
    (p : FinStrictWalk551 edge length i j) :
    ∃ xs, xs.length = length ∧ FinTrail551 edge xs i j := by
  induction p with
  | nil => exact ⟨[],rfl,.nil _⟩
  | step step rest ih =>
    obtain ⟨xs,len,trail⟩ := ih
    exact ⟨_ :: xs,congrArg (·+1) len,.cons step trail⟩

theorem finite_source_trail_recovers_a_walk_at_its_length551
    {n : Nat} {edge : Fin n → Fin n → Bool} {xs i j}
    (p : FinTrail551 edge xs i j) : FinStrictWalk551 edge xs.length i j := by
  induction p with
  | nil => exact .nil _
  | cons step rest ih => exact .step step ih

theorem a_vertex_in_the_source_trail_starts_a_nonempty_suffix551
    {n : Nat} {edge : Fin n → Fin n → Bool} {xs i j}
    (p : FinTrail551 edge xs i j) {vertex} (mem : vertex ∈ xs) :
    ∃ tail, tail ≠ [] ∧ tail.length ≤ xs.length ∧ FinTrail551 edge tail vertex j := by
  induction p with
  | nil => cases mem
  | cons step rest ih =>
    rcases List.mem_cons.mp mem with rfl|later
    · exact ⟨_,List.cons_ne_nil _ _,Nat.le_refl _,.cons step rest⟩
    · obtain ⟨tail,nonempty,len,trail⟩ := ih later
      exact ⟨tail,nonempty,Nat.le_trans len (Nat.le_succ _),trail⟩

theorem a_repeated_source_vertex_can_be_erased_without_erasing_the_last_step551
    {n : Nat} {edge : Fin n → Fin n → Bool} {xs i j}
    (p : FinTrail551 edge xs i j) (duplicate : ¬ xs.Nodup) :
    ∃ ys, ys ≠ [] ∧ ys.length < xs.length ∧ FinTrail551 edge ys i j := by
  induction p with
  | nil => exact False.elim (duplicate List.nodup_nil)
  | @cons i next j tail step rest ih =>
    by_cases again : i ∈ tail
    · obtain ⟨ys,nonempty,len,trail⟩ := a_vertex_in_the_source_trail_starts_a_nonempty_suffix551 rest again
      exact ⟨ys,nonempty,Nat.lt_succ_of_le len,trail⟩
    · have dupTail : ¬ tail.Nodup := fun okay => duplicate (List.nodup_cons.mpr ⟨again,okay⟩)
      obtain ⟨ys,nonempty,len,trail⟩ := ih dupTail
      exact ⟨i::ys,List.cons_ne_nil _ _,Nat.succ_lt_succ len,.cons step trail⟩

theorem a_nonempty_source_trail_has_a_nonempty_nodup_representative551
    {n : Nat} {edge : Fin n → Fin n → Bool} {xs i j}
    (p : FinTrail551 edge xs i j) (nonempty : xs ≠ []) :
    ∃ ys, ys ≠ [] ∧ ys.Nodup ∧ FinTrail551 edge ys i j := by
  have aux : ∀ k, ∀ xs : List (Fin n), xs.length = k → FinTrail551 edge xs i j →
      xs ≠ [] → ∃ ys, ys ≠ [] ∧ ys.Nodup ∧ FinTrail551 edge ys i j := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro xs size trail nonzero
      by_cases already : xs.Nodup
      · exact ⟨xs,nonzero,already,trail⟩
      · obtain ⟨ys,nonempty,len,newTrail⟩ :=
          a_repeated_source_vertex_can_be_erased_without_erasing_the_last_step551 trail already
        exact ih ys.length (size ▸ len) ys rfl newTrail nonempty
  exact aux xs.length xs rfl p nonempty

theorem every_positive_finite_walk_has_a_representative_within_the_vertex_count551
    {n : Nat} {edge : Fin n → Fin n → Bool} {i j k}
    (p : FinStrictWalk551 edge (k+1) i j) :
    ∃ t, t < n ∧ FinStrictWalk551 edge (t+1) i j := by
  obtain ⟨xs,len,trail⟩ := finite_walk_has_exact_source_trail551 p
  have positive : xs ≠ [] := List.length_pos_iff.mp (by rw [len]; exact Nat.zero_lt_succ _)
  obtain ⟨ys,nonempty,unique,short⟩ := a_nonempty_source_trail_has_a_nonempty_nodup_representative551 trail positive
  have lenBound := List.Nodup.length_le_of_subset unique (fun v _ => List.mem_finRange v)
  simp only [List.length_finRange] at lenBound
  have pos := List.length_pos_iff.mpr nonempty
  refine ⟨ys.length-1,by omega,?_⟩
  have same : ys.length-1+1 = ys.length := by omega
  rw [same]
  exact finite_source_trail_recovers_a_walk_at_its_length551 short

/-- Search using only a finite Bool edge table. The length proof gives
enough steps without the caller supplying an arbitrary iteration budget. -/
def exactLengthGraphWalk551 {n : Nat} (edge : Fin n → Fin n → Bool) :
    Nat → Fin n → Fin n → Bool
  | 0,i,j => decide (i = j)
  | k+1,i,j => (List.finRange n).any (fun h => edge i h && exactLengthGraphWalk551 edge k h j)

theorem exactLengthGraphWalk551_spec {n : Nat} (edge : Fin n → Fin n → Bool)
    (length : Nat) (i j : Fin n) :
    exactLengthGraphWalk551 edge length i j = true ↔ FinStrictWalk551 edge length i j := by
  induction length generalizing i j with
  | zero =>
    constructor
    · intro ok
      have same : i = j := of_decide_eq_true ok
      subst j
      exact .nil i
    · intro p
      cases p
      simp [exactLengthGraphWalk551]
  | succ length ih =>
    constructor
    · intro ok
      rw [exactLengthGraphWalk551,List.any_eq_true] at ok
      obtain ⟨h,_,both⟩ := ok
      obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp both
      exact .step first ((ih h j).mp last)
    · intro p
      cases p with
      | @step _ h _ _ first last =>
        rw [exactLengthGraphWalk551,List.any_eq_true]
        exact ⟨h,List.mem_finRange _,Bool.and_eq_true_iff.mpr ⟨first,(ih h j).mpr last⟩⟩

def finiteCoverReturn551 {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n) : Bool :=
  (List.range n).any (fun k => exactLengthGraphWalk551 edge (k+1) root root)

theorem finiteCoverReturn551_spec {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n) :
    finiteCoverReturn551 edge root = true ↔ ∃ k, FinStrictWalk551 edge (k+1) root root := by
  unfold finiteCoverReturn551
  rw [List.any_eq_true]
  constructor
  · rintro ⟨k,_,ready⟩
    exact ⟨k,(exactLengthGraphWalk551_spec edge _ _ _).mp ready⟩
  · rintro ⟨k,walk⟩
    obtain ⟨t,bound,short⟩ := every_positive_finite_walk_has_a_representative_within_the_vertex_count551 walk
    exact ⟨t,List.mem_range.mpr bound,(exactLengthGraphWalk551_spec edge _ _ _).mpr short⟩

theorem computed_cycle_in_a_faithful_finite_cover_is_exact_for_one_model551
    {table : Registry} {m : Assignment550} {extra : Endpoint Nat → Endpoint Nat → Prop} {n}
    (cover : FixedModelQuotientCover551 table m extra n) (root : Endpoint Nat)
    (known : cover.support root) :
    finiteCoverReturn551 cover.edge (cover.key root) = true ↔
      DeclaredStrictReturn table m extra root :=
  (finiteCoverReturn551_spec cover.edge (cover.key root)).trans
    (a_finite_cover_cycle_iff_the_original_strict_return_in_the_same_model551 cover root known)

end Yulang.I107FixedGoals550
