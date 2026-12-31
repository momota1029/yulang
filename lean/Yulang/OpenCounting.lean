import Yulang.SignedStructural

/-!
# Edge lower bounds for a rectangle of flows

Each producer must be able to leave toward a chosen consumer or
an auxiliary. Dually, each consumer needs an entrance from a chosen
producer or an auxiliary. Sample two distinct endpoints on each side.
Each edge supplies at most two of the resulting obligations.
-/

namespace Yulang.OpenGraph.Flow

abbrev Node (n m k : Nat) := Fin n ⊕ (Fin m ⊕ Fin k)
abbrev Edge (n m k : Nat) := Node n m k × Node n m k

variable {n m k : Nat}

def Covers (g : List (Edge n m k)) : Prop :=
  ∀ (i : Fin n) (j : Fin m),
    (∃ z, (Sum.inl i, z) ∈ g ∧ (z = Sum.inr (Sum.inl j) ∨ ∃ a, z = Sum.inr (Sum.inr a))) ∧
    (∃ z, (z, Sum.inr (Sum.inl j)) ∈ g ∧ (z = Sum.inl i ∨ ∃ a, z = Sum.inr (Sum.inr a)))

private def send (j : Fin m) : Edge n m k → Option (Fin n)
  | (.inl x, .inr (.inl y)) => if j = y then some x else none
  | (.inl x, .inr (.inr _)) => some x
  | _ => none

private def receive (i : Fin n) : Edge n m k → Option (Fin m)
  | (.inl x, .inr (.inl y)) => if i = x then some y else none
  | (.inr (.inr _), .inr (.inl y)) => some y
  | _ => none

private theorem send_bound (g : List (Edge n m k)) (h : Covers g) (j : Fin m) :
    n ≤ (g.filterMap (send j)).length := by
  have sub : List.finRange n ⊆ g.filterMap (send j) := by
    intro i _
    obtain ⟨z, hz, rfl | ⟨a, rfl⟩⟩ := (h i j).1
    · exact List.mem_filterMap.mpr ⟨_, hz, by simp [send]⟩
    · exact List.mem_filterMap.mpr ⟨_, hz, rfl⟩
  simpa using (List.nodup_finRange n).length_le_of_subset sub

private theorem receive_bound (g : List (Edge n m k)) (h : Covers g) (i : Fin n) :
    m ≤ (g.filterMap (receive i)).length := by
  have sub : List.finRange m ⊆ g.filterMap (receive i) := by
    intro j _
    obtain ⟨z, hz, rfl | ⟨a, rfl⟩⟩ := (h i j).2
    · exact List.mem_filterMap.mpr ⟨_, hz, by simp [receive]⟩
    · exact List.mem_filterMap.mpr ⟨_, hz, rfl⟩
  simpa using (List.nodup_finRange m).length_le_of_subset sub

private theorem cons_count {α β : Type} (f : α → Option β) (e : α) (es : List α) :
    ((e :: es).filterMap f).length =
      (f e).toList.length + (es.filterMap f).length := by
  rw [List.filterMap_cons]
  cases f e <;> simp [Nat.add_comm]

private theorem two_samples {i i' : Fin n} (hi : i ≠ i') (x : Fin n) {α : Type} (y : α) :
    (if i = x then some y else none).toList.length +
      (if i' = x then some y else none).toList.length ≤ 1 := by
  split <;> split <;> simp_all

private theorem edge_bound {i i' : Fin n} {j j' : Fin m} (hi : i ≠ i') (hj : j ≠ j')
    (e : Edge n m k) :
    (send j e).toList.length + (send j' e).toList.length +
      (receive i e).toList.length + (receive i' e).toList.length ≤ 2 := by
  rcases e with ⟨x | y | a, u | v | b⟩ <;> simp [send, receive]
  have := two_samples hi x v
  have := two_samples hj v x
  omega

private theorem count_bound {i i' : Fin n} {j j' : Fin m} (hi : i ≠ i') (hj : j ≠ j')
    (g : List (Edge n m k)) :
    (g.filterMap (send j)).length + (g.filterMap (send j')).length +
      (g.filterMap (receive i)).length + (g.filterMap (receive i')).length ≤ 2 * g.length := by
  induction g with
  | nil => simp
  | cons e es ih =>
    have := edge_bound hi hj e
    simp only [cons_count, List.length_cons]
    omega

theorem lower_bound (g : List (Edge n m k)) (h : Covers g) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    n + m ≤ g.length := by
  let i : Fin n := ⟨0, by omega⟩
  let i' : Fin n := ⟨1, hn⟩
  let j : Fin m := ⟨0, by omega⟩
  let j' : Fin m := ⟨1, hm⟩
  have := count_bound (show i ≠ i' by simp [i, i']) (show j ≠ j' by simp [j, j']) g
  have := send_bound g h j
  have := send_bound g h j'
  have := receive_bound g h i
  have := receive_bound g h i'
  omega

/-- Without auxiliaries every pair needs its own direct edge. -/
theorem original_bound (g : List (Edge n m 0)) (h : Covers g) :
    n * m ≤ g.length := by
  let address : Edge n m 0 → Nat
    | (.inl x, .inr (.inl y)) => y.val + m * x.val
    | _ => 0
  have sub : List.range (n * m) ⊆ g.map address := by
    intro t mem
    have lt := List.mem_range.mp mem
    have pos : 0 < m := Nat.pos_of_ne_zero (by intro hm; simp [hm] at lt)
    let i : Fin n := ⟨t / m, (Nat.div_lt_iff_lt_mul pos).mpr lt⟩
    let j : Fin m := ⟨t % m, Nat.mod_lt t pos⟩
    obtain ⟨z, hz, rfl | ⟨a, _⟩⟩ := (h i j).1
    · exact List.mem_map.mpr ⟨_, hz, Nat.mod_add_div t m⟩
    · exact Fin.elim0 a
  simpa using List.nodup_range.length_le_of_subset sub

end Yulang.OpenGraph.Flow
