import Yulang.OutputShare

/-!
# Arithmetic carrier selection by earliest reachable position

At the naming loop in Boundary.arithmetic the graph and the initial keys
of values are fixed. The input lists value roots in source order after
skipping divisions. Returning positions retains the original carrier
even if several different carriers have the same value root.
-/
namespace Yulang.UnifiedInference.CarrierShare

open SccProjection
open SccProjection.Region (visit)
open AssociatedBounds.OutputShare (Frontier)

variable {g : Graph}

/-- An initial key has rank zero. An absent root gets the sentinel n+1.
This specifies a first-occurrence table, independent of how it is populated. -/
def rank (initial : Nat → Bool) (xs : List Nat) (i : Nat) : Nat :=
  if initial i then 0 else xs.idxOf i + 1

def minimum (cost : Nat → Nat) (top : Nat) (xs : List Nat) : Nat :=
  xs.foldr (fun i r => min (cost i) r) top

def cone (g : Graph) (cost : Nat → Nat) (top i : Nat) : Nat :=
  minimum cost top (visit g i)

theorem le_minimum (cost : Nat → Nat) (top t : Nat) (xs : List Nat) :
    t ≤ minimum cost top xs ↔ t ≤ top ∧ ∀ i ∈ xs, t ≤ cost i := by
  induction xs with
  | nil => simp [minimum]
  | cons i xs ih =>
    change t ≤ min (cost i) (minimum cost top xs) ↔ _
    rw [Nat.le_min, ih, List.forall_mem_cons, and_left_comm]

/-- A closed frontier can include overlapping cones and repeated roots. -/
theorem reuse_minimum {i : Nat} {fresh roots : List Nat}
    (front : Frontier g i fresh roots) (ok : Bounded g) (inside : i < g.size)
    (cost : Nat → Nat) (top : Nat) (saved : Nat → Nat)
    (cache : ∀ j ∈ roots, saved j = cone g cost top j) :
    min (minimum cost top fresh) (minimum saved top roots) = cone g cost top i := by
  suffices h : ∀ t, t ≤ min (minimum cost top fresh) (minimum saved top roots) ↔
      t ≤ cone g cost top i from Nat.le_antisymm ((h _).mp .refl) ((h _).mpr .refl)
  intro t
  rw [Nat.le_min, le_minimum, le_minimum, cone, le_minimum]
  simp only [← front.cover ok inside, List.forall_mem_append, List.mem_flatMap]
  constructor
  · rintro ⟨⟨ht, localCost⟩, _, cached⟩
    refine ⟨ht, ?_, localCost⟩
    rintro j ⟨a, ha, hj⟩
    have bound := cached a ha
    rw [cache a ha, cone, le_minimum] at bound
    exact bound.2 j hj
  · rintro ⟨ht, reaches, localCost⟩
    refine ⟨⟨ht, localCost⟩, ht, ?_⟩
    intro a ha
    rw [cache a ha, cone, le_minimum]
    exact ⟨ht, fun j hj => reaches j ⟨a, ha, hj⟩⟩

def insert (marks : Nat → Bool) (i j : Nat) : Bool :=
  marks j || i == j

/-- Original sequential test with mutation only for newly selected roots. -/
def greedy (g : Graph) (marks : Nat → Bool) (t : Nat) : List Nat → List Nat
  | [] => []
  | i :: rest =>
    if (visit g i).any marks then greedy g marks (t+1) rest
    else t :: greedy g (insert marks i) (t+1) rest

/-- Test a static table, retaining the order of the selected positions. -/
def select (saved : Nat → Nat) (t : Nat) : List Nat → List Nat
  | [] => []
  | i :: rest =>
    if saved i = t then t :: select saved (t+1) rest
    else select saved (t+1) rest

private def Free (g : Graph) (marks : Nat → Bool) (i : Nat) : Prop :=
  ∀ j, Path g i j → marks j ≠ true

private theorem free_iff (ok : Bounded g) {i : Nat} (inside : i < g.size)
    (marks : Nat → Bool) :
    Free g marks i ↔ (visit g i).any marks ≠ true := by
  simp only [Free, ne_eq, List.any_eq_true, (Region.correct ok inside).exact,
    not_exists, not_and]

/-- Every already queried root acts as a mark for future tests.
A skipped root already reaches a mark, so transitivity suffices. -/
private def Invariant (g : Graph) (initial marks : Nat → Bool) (past : List Nat) : Prop :=
  ∀ i, Free g marks i ↔ ∀ j, Path g i j → initial j ≠ true ∧ j ∉ past

variable {initial marks : Nat → Bool} {past : List Nat}

private theorem advance (inv : Invariant g initial marks past) (i : Nat) :
    Invariant g initial (insert marks i) (past ++ [i]) := by
  intro a
  have step : Free g (insert marks i) a ↔ Free g marks a ∧ ¬ Path g a i := by
    simp only [Free, insert, ne_eq, Bool.or_eq_true, beq_iff_eq, not_or]
    constructor
    · exact fun h => ⟨fun j hj => (h j hj).1, fun hi => (h i hi).2 rfl⟩
    · exact fun ⟨h, no⟩ j hj => ⟨h j hj, fun e => no (e.symm ▸ hj)⟩
  rw [step, inv a]
  simp only [List.mem_append, List.mem_singleton, not_or]
  constructor
  · exact fun ⟨h, no⟩ j hj => ⟨(h j hj).1, (h j hj).2, fun e => no (e ▸ hj)⟩
  · exact fun h => ⟨fun j hj => ⟨(h j hj).1, (h j hj).2.1⟩,
      fun hi => (h i hi).2.2 rfl⟩

private theorem skip (inv : Invariant g initial marks past) {i : Nat}
    (hit : ¬ Free g marks i) : Invariant g initial marks (past ++ [i]) := by
  intro a
  rw [← advance inv i a]
  constructor
  · intro free j hj
    simp only [insert, ne_eq, Bool.or_eq_true, beq_iff_eq, not_or]
    refine ⟨free j hj, ?_⟩
    rintro rfl
    exact hit fun k hk => free k (hj.trans hk)
  · intro free j hj e
    exact free j hj (by simp [insert, e])

private theorem before (initial : Nat → Bool) (past rest : List Nat) (j : Nat) :
    past.length + 1 ≤ rank initial (past ++ rest) j ↔ initial j ≠ true ∧ j ∉ past := by
  by_cases seen : j ∈ past
  · have lt := List.idxOf_lt_length_of_mem seen
    unfold rank
    rw [List.idxOf_append, ite_eq_left seen]
    split <;> simp [seen] <;> omega
  · cases e : initial j <;> simp [rank, e, seen, List.idxOf_append]

/-- The root itself is reachable, so the comparison ≥ can use equality. -/
private theorem decision (ok : Bounded g) {i : Nat} (inside : i < g.size)
    (inv : Invariant g initial marks past) (rest : List Nat) :
    let xs := past ++ i :: rest
    cone g (rank initial xs) (xs.length + 1) i = past.length + 1 ↔
      (visit g i).any marks ≠ true := by
  intro xs
  have self : rank initial xs i ≤ past.length + 1 := by
    have bound := List.idxOf_le_length (l := past) (a := i)
    simp only [rank, xs, List.idxOf_append, List.idxOf_cons_self]
    split
    · exact Nat.zero_le _
    · split <;> omega
  have le : cone g (rank initial xs) (xs.length + 1) i ≤ past.length + 1 := by
    apply Nat.le_trans _ self
    exact ((le_minimum _ _ _ _).mp (Nat.le_refl _)).2 i
      (((Region.correct ok inside).exact i).mpr .start)
  rw [← free_iff ok inside, inv i, Nat.le_antisymm_iff, and_iff_right le, cone, le_minimum]
  simp only [xs, List.length_append, List.length_cons, (Region.correct ok inside).exact, before]
  exact and_iff_right (by omega)

private theorem run (ok : Bounded g) (saved : Nat → Nat) (rest : List Nat)
    (valid : ∀ i ∈ rest, i < g.size)
    (inv : Invariant g initial marks past)
    (cache : ∀ i ∈ rest, saved i =
      cone g (rank initial (past ++ rest)) ((past ++ rest).length + 1) i) :
    select saved (past.length + 1) rest = greedy g marks (past.length + 1) rest := by
  induction rest generalizing past marks with
  | nil => rfl
  | cons i rest ih =>
    obtain ⟨inside, valid⟩ := List.forall_mem_cons.mp valid
    obtain ⟨here, cache⟩ := List.forall_mem_cons.mp cache
    have step {m : Nat → Bool} (next : Invariant g initial m (past ++ [i])) :
        select saved (past.length + 1 + 1) rest = greedy g m (past.length + 1 + 1) rest := by
      simpa using ih valid next (by simpa using cache)
    have eq := decision ok inside inv rest
    dsimp only at eq
    rw [select, greedy, here]
    by_cases hit : (visit g i).any marks = true
    · rw [ite_eq_left hit, ite_eq_right (fun h => (eq.mp h) hit)]
      exact step (skip inv (fun free => (free_iff ok inside marks).mp free hit))
    · rw [ite_eq_right hit, ite_eq_left (eq.mpr hit), step (advance inv i)]

/-- Any implementation of the cone minima gives exactly the same ordered
insertion positions, including for duplicate or mutually reachable roots. -/
theorem selected_eq (ok : Bounded g) (initial : Nat → Bool) (xs : List Nat)
    (valid : ∀ i ∈ xs, i < g.size) (saved : Nat → Nat)
    (cache : ∀ i ∈ xs, saved i = cone g (rank initial xs) (xs.length + 1) i) :
    select saved 1 xs = greedy g initial 1 xs := by
  apply run (past := []) (initial := initial) ok saved xs valid _ cache
  simp [Invariant, Free]

end Yulang.UnifiedInference.CarrierShare
