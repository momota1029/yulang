import Yulang.GeneralDeclarativeI65I74G17Support531

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.ExactUnfinished531

structure SupportRule531 where
  target : Nat
  needs : List Nat
  deriving DecidableEq, Repr

structure ConjunctiveTable531 where
  originalSites : List Nat
  grounded : Nat → Bool
  rules : List SupportRule531

/-- Finite original justification. Every head prerequisite must be
derived, not merely reached by another path in the untyped graph. -/
inductive GroundProof531 (g : ConjunctiveTable531) : Nat → Prop where
  | base (atSite : n ∈ g.originalSites) (independent : g.grounded n = true) : GroundProof531 g n
  | rule (inBook : r ∈ g.rules) (head : r.target ∈ g.originalSites)
      (each : ∀ n ∈ r.needs, GroundProof531 g n) : GroundProof531 g r.target

def stepTest531 (g : ConjunctiveTable531) (before : List Nat) (n : Nat) : Bool :=
  before.contains n || (g.grounded n ||
    g.rules.any (fun r => decide (r.target = n) && r.needs.all before.contains))

def closureStep531 (g : ConjunctiveTable531) (before : List Nat) : List Nat :=
  g.originalSites.filter (stepTest531 g before)

def round531 (g : ConjunctiveTable531) : Nat → List Nat
  | 0 => []
  | k+1 => closureStep531 g (round531 g k)

theorem closure_step_has_only_a_previous_fact_or_a_whole_rule531
    (g : ConjunctiveTable531) (before : List Nat) (n : Nat) :
    n ∈ closureStep531 g before ↔
      n ∈ g.originalSites ∧
        (n ∈ before ∨ g.grounded n = true ∨
          ∃ r ∈ g.rules, r.target = n ∧ ∀ a ∈ r.needs, a ∈ before) := by
  simp only [closureStep531,stepTest531,List.mem_filter,Bool.or_eq_true,List.contains_iff_mem,
    List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]

theorem every_finite_round_has_inductive_source_proof531 (g : ConjunctiveTable531) (k n : Nat) :
    n ∈ round531 g k → GroundProof531 g n := by
  induction k generalizing n with
  | zero => simp [round531]
  | succ k ih =>
    intro known
    obtain ⟨site,old|seed|⟨r,atR,rfl,prereqs⟩⟩ :=
      (closure_step_has_only_a_previous_fact_or_a_whole_rule531 ..).mp known
    · exact ih n old
    · exact .base site seed
    · exact .rule atR site (fun n atN => ih n (prereqs n atN))

private theorem filter_test_sublist531 {p q : Nat → Bool} (L : List Nat)
    (mono : ∀ n ∈ L, p n = true → q n = true) :
    List.Sublist (L.filter p) (L.filter q) := by
  induction L with
  | nil => exact .slnil
  | cons n tail ih =>
    have next : List.Sublist (tail.filter p) (tail.filter q) :=
      ih (fun m atM h => mono m (List.mem_cons_of_mem _ atM) h)
    cases hp : p n with
    | false =>
      cases hq : q n with
      | false => simpa only [List.filter_cons,hp,hq,Bool.false_eq_true,ite_false] using next
      | true => simpa only [List.filter_cons,hp,hq,Bool.false_eq_true,ite_false,ite_true] using next.cons n
    | true =>
      have hq : q n = true := mono n List.mem_cons_self hp
      simpa only [List.filter_cons,hp,hq,ite_true] using next.cons_cons n

theorem step_keeps_order_and_is_monotone531 (g : ConjunctiveTable531) {a b : List Nat}
    (sub : a ⊆ b) : List.Sublist (closureStep531 g a) (closureStep531 g b) := by
  apply filter_test_sublist531
  intro n site old
  have oldMem := (closure_step_has_only_a_previous_fact_or_a_whole_rule531 g a n).mp
    (List.mem_filter.mpr ⟨site,old⟩)
  apply (List.mem_filter.mp ((closure_step_has_only_a_previous_fact_or_a_whole_rule531 g b n).mpr ⟨site,?_⟩)).2
  rcases oldMem.2 with got|seed|⟨r,member,same,needed⟩
  · exact .inl (sub got)
  · exact .inr (.inl seed)
  · exact .inr (.inr ⟨r,member,same,fun x atX => sub (needed x atX)⟩)

theorem finite_rounds_only_extend_the_original_order531 (g : ConjunctiveTable531) (k : Nat) :
    List.Sublist (round531 g k) (round531 g (k+1)) := by
  induction k with
  | zero => exact List.nil_sublist _
  | succ k ih => exact step_keeps_order_and_is_monotone531 g ih.subset

private theorem round_length_bound531 (g : ConjunctiveTable531) (k : Nat) :
    (round531 g k).length ≤ g.originalSites.length := by
  cases k with
  | zero => exact Nat.zero_le _
  | succ _ => exact List.filter_sublist.length_le

private theorem round_difference_gives_strict_length531 (g : ConjunctiveTable531) (k : Nat)
    (different : round531 g k ≠ round531 g (k+1)) :
    (round531 g k).length < (round531 g (k+1)).length := by
  have ordered := finite_rounds_only_extend_the_original_order531 g k
  apply Nat.lt_of_le_of_ne ordered.length_le
  intro eq
  exact different (ordered.eq_of_length eq)

private theorem round_strict_growth_has_used_a_new_site531 (g : ConjunctiveTable531) (k : Nat) :
    round531 g k ≠ round531 g (k+1) → k+1 ≤ (round531 g (k+1)).length := by
  induction k with
  | zero =>
    intro different
    have more := round_difference_gives_strict_length531 g 0 different
    change 0 < (round531 g 1).length at more
    exact Nat.succ_le_of_lt more
  | succ k ih =>
    intro different
    have previous : round531 g k ≠ round531 g (k+1) :=
      fun eq => different (congrArg (closureStep531 g) eq)
    have lower := ih previous
    have more := round_difference_gives_strict_length531 g (k+1) different
    omega

def finiteGrounds531 (g : ConjunctiveTable531) : List Nat :=
  round531 g g.originalSites.length

theorem exact_finite_ground_set_is_closed_after_at_most_one_round_per_original_site531
    (g : ConjunctiveTable531) :
    closureStep531 g (finiteGrounds531 g) = finiteGrounds531 g := by
  by_cases same : closureStep531 g (finiteGrounds531 g) = finiteGrounds531 g
  · exact same
  · have h := round_strict_growth_has_used_a_new_site531 g g.originalSites.length (Ne.symm same)
    have le := round_length_bound531 g (g.originalSites.length+1)
    omega

theorem finite_ground_check_iff_inductive_proof_using_all_required_sources531
    (g : ConjunctiveTable531) (n : Nat) : n ∈ finiteGrounds531 g ↔ GroundProof531 g n := by
  constructor
  · exact every_finite_round_has_inductive_source_proof531 g _ n
  · intro proof
    induction proof with
    | base site seed =>
      rw [←exact_finite_ground_set_is_closed_after_at_most_one_round_per_original_site531 g]
      exact (closure_step_has_only_a_previous_fact_or_a_whole_rule531 ..).mpr ⟨site,.inr (.inl seed)⟩
    | rule inBook site _ rec =>
      rw [←exact_finite_ground_set_is_closed_after_at_most_one_round_per_original_site531 g]
      exact (closure_step_has_only_a_previous_fact_or_a_whole_rule531 ..).mpr
        ⟨site,.inr (.inr ⟨_,inBook,rfl,rec⟩)⟩

end Yulang.GeneralDeclarativeI65.I72.ExactUnfinished531
