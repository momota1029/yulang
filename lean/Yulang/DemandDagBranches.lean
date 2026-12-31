import Yulang.DemandDagBudget

/-!
# Register expansions across alternatives at the root

The projections of the register demands remain conjunctive. The
initial circuit may contain any mixture of conjunction and disjunction.
A disjunction runs both sides and discards their additions to the
table. We count groups of atoms sharing a table, charging each group at
most the part of the budget missing from the original table.
-/

namespace Yulang.Demand.Interface.Dag

variable {α : Type}

def alternatives : Circuit α → Nat
  | .both p q => alternatives p + alternatives q
  | .either p q => alternatives p + alternatives q + 1
  | _ => 0

namespace Budget

/-- An atom outside any disjunction can contribute to the final table.
All such atoms together require at most one copy of the budget. -/
def retained : Circuit α → Nat
  | .atom _ => 1
  | .both p q => max (retained p) (retained q)
  | _ => 0

/-- Count the groups whose additions are discarded by disjunctions. -/
def discarded : Circuit α → Nat
  | .both p q => discarded p + discarded q
  | .either p q => discarded p + retained p + (discarded q + retained q)
  | _ => 0

def groups (q : Circuit α) := discarded q + retained q

theorem retained_le (q : Circuit α) : retained q ≤ 1 := by
  induction q <;> simp only [retained] <;> omega

theorem discarded_le (q : Circuit α) : discarded q ≤ 2 * alternatives q := by
  induction q with
  | yes | no | atom => exact Nat.le_refl _
  | both p q hp hq => rw [discarded, alternatives]; omega
  | either p q hp hq =>
    have := retained_le p
    have := retained_le q
    rw [discarded, alternatives]
    omega

theorem groups_le (q : Circuit α) :
    groups q ≤ min q.atomCount (1 + 2 * alternatives q) := by
  rw [Nat.le_min]
  constructor
  · induction q <;> simp only [groups, Circuit.atomCount, retained, discarded] at * <;> omega
  · have := discarded_le q
    have := retained_le q
    unfold groups
    omega

/-- The first inequality tracks how much budget remains. The second
charges unrecoverable work to discarded groups. The third drops the
charge for the outer group if no atom can contribute to it. -/
structure Cost (q : Circuit α) (before after n : Nat) : Prop where
  shrinks : after ≤ before
  pays : n + after ≤ before + before * discarded q
  work : n ≤ before * groups q

variable {p q : Circuit α} {b u t n m : Nat}

theorem Cost.both (left : Cost p b u n) (right : Cost q u t m) :
    Cost (.both p q) b t (n + m) := by
  have paid : n + m + t ≤ b + b * discarded (.both p q) := by
    have := left.pays
    have := right.pays
    have := Nat.mul_le_mul_right (discarded q) left.shrinks
    rw [discarded, Nat.mul_add]
    omega
  refine ⟨Nat.le_trans right.shrinks left.shrinks, paid, ?_⟩
  by_cases h : retained (.both p q) = 0
  · have hp : retained p = 0 := by rw [retained] at h; omega
    have hq : retained q = 0 := by rw [retained] at h; omega
    have l := left.work
    have r := right.work
    simp only [groups, hp, hq, Nat.add_zero] at l r
    rw [groups, h, Nat.add_zero, discarded, Nat.mul_add]
    exact Nat.add_le_add l (Nat.le_trans r (Nat.mul_le_mul_right _ left.shrinks))
  · have one : retained (.both p q) = 1 := by have := retained_le (.both p q); omega
    rw [groups, one, Nat.mul_add, Nat.mul_one]
    omega

theorem Cost.either (left : Cost p b u n) (right : Cost q b t m) :
    Cost (.either p q) b b (n + m) := by
  have bound : n + m ≤ b * discarded (.either p q) := by
    rw [discarded, Nat.mul_add]
    exact Nat.add_le_add left.work right.work
  exact ⟨Nat.le_refl _, by omega, by simpa [groups, retained] using bound⟩

end Budget

variable {d : Nat} {K ι : Type} [DecidableEq K]
  {lookup : Nat → Option (Port (ι ⊕ Nat) d K)} {fuel : Nat}
  {q : Circuit (Test (ι ⊕ Nat) d K)} {r : Circuit (Test ι d K)}
  {s t : Seen d K} {n : Nat}

local notation "D" => List (Nat × Need d K)

theorem walk_branches_cost (B : D) (cover : Requires q (fun i x => (i, x) ∈ B))
    (closed : ∀ i x, (i, x) ∈ B → ∀ p, lookup i = some p → Covered B (Need.project x p))
    (found : walk (step lookup fuel) q s = some (r, t, n)) :
    Budget.Cost q (remaining B s) (remaining B t) n := by
  induction q generalizing s r t n with
  | yes | no =>
    cases found
    exact ⟨Nat.le_refl _, by simp [Budget.discarded], Nat.zero_le _⟩
  | atom a =>
    have h := (Budget.discharge_progress closed
      (q := .atom a) ⟨trivial, cover⟩ found).pays
    constructor
    · omega
    · simpa [Budget.discarded] using h
    · simp [Budget.groups, Budget.discarded, Budget.retained]
      omega
  | both p q left right =>
    simp only [walk, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
      pure, Option.some.injEq, Prod.mk.injEq] at found
    obtain ⟨l, u, nl, hl, r, v, nr, hr, rfl, rfl, rfl⟩ := found
    obtain ⟨hp, hq⟩ := Budget.requires_both.mp cover
    exact (left hp hl).both (right hq hr)
  | either p q left right =>
    simp only [walk, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
      pure, Option.some.injEq, Prod.mk.injEq] at found
    obtain ⟨l, u, nl, hl, r, v, nr, hr, rfl, rfl, rfl⟩ := found
    simp only [Requires, Circuit.atoms_either, List.mem_append] at cover
    exact (left (fun i x mem => cover i x (.inl mem)) hl).either
      (right (fun i x mem => cover i x (.inr mem)) hr)

/-- A warm table pays only for missing entries. The count of groups
also caps the number of copies by the number of root atoms. -/
theorem walk_branches_le (B : D) (cover : Requires q (fun i x => (i, x) ∈ B))
    (closed : ∀ i x, (i, x) ∈ B → ∀ p, lookup i = some p → Covered B (Need.project x p))
    (found : walk (step lookup fuel) q s = some (r, t, n)) :
    n ≤ remaining B s * min q.atomCount (1 + 2 * alternatives q) :=
  Nat.le_trans (walk_branches_cost B cover closed found).work
    (Nat.mul_le_mul_left _ (Budget.groups_le q))

theorem discharge_branches_le (B : D) (cover : Requires q (fun i x => (i, x) ∈ B))
    (closed : ∀ i x, (i, x) ∈ B → ∀ p, lookup i = some p → Covered B (Need.project x p))
    (found : discharge lookup fuel q = some (r, t, n)) :
    n ≤ B.length * (1 + 2 * alternatives q) :=
  Nat.le_trans (walk_branches_le B cover closed found)
    (Nat.mul_le_mul (List.length_filter_le _ _) (Nat.min_le_right _ _))

namespace Budget

/-- A family attaining the full factor whenever the original
conjunctive query consumes the whole budget. Each alternative discards
the table twice, and the final copy keeps its additions. -/
def copies (p : Circuit α) : Nat → Circuit α
  | 0 => p
  | k + 1 => .both (.either p p) (copies p k)

theorem copies_alternatives {p : Circuit α} (h : Conjunctive p) (k : Nat) :
    alternatives (copies p k) = k := by
  have zero : alternatives p = 0 := by
    clear k
    induction p with
    | yes | no | atom => rfl
    | both p q l r => rw [alternatives, l h.1, r h.2]
    | either p q => exact False.elim h
  induction k with
  | zero => exact zero
  | succ k ih => rw [copies, alternatives, alternatives, zero, ih]; omega

omit [DecidableEq K] in
theorem copies_requires {f : Nat → Need d K → Prop} (h : Requires q f) (k : Nat) :
    Requires (copies q k) f := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [copies, requires_both]
    refine ⟨?_, ih⟩
    intro i x mem
    rw [Circuit.atoms_either, List.mem_append, or_self] at mem
    exact h i x mem

theorem walk_copies {β σ : Type} {f : α → σ → Option (Circuit β × σ × Nat)}
    {p : Circuit α} {z : Circuit β} {u v : σ}
    (found : walk f p u = some (z, v, n)) (k : Nat) :
    ∃ out, walk f (copies p k) u = some (out, v, n * (1 + 2 * k)) := by
  induction k with
  | zero => exact ⟨z, by simpa [copies] using found⟩
  | succ k ih =>
    obtain ⟨out, ok⟩ := ih
    refine ⟨(z.disj z).conj out, ?_⟩
    rw [copies, walk, walk, found]
    simp only [Option.bind_eq_bind, Option.bind_some, pure, ok, Option.some.injEq,
      Prod.mk.injEq, true_and]
    simp only [Nat.mul_succ, Nat.mul_add]
    omega

end Budget
end Yulang.Demand.Interface.Dag
