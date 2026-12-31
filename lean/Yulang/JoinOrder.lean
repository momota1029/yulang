import Std

/-! A bounded join probe can observe the order of a hash table. The
layout takes the entire insertion history of keys and gives groups
of insertion positions in traversal order. It can retain all updates
to a key or just the last one. No commutativity of the probe is needed. -/
namespace Yulang.JoinOrder

theorem logical_injective (gap : Nat → Nat)
    (mono : ∀ i j, i ≤ j → gap i ≤ gap j) :
    Function.Injective (fun i => i + gap i) := by
  intro i j eq
  change i + gap i = j + gap j at eq
  rcases Nat.le_total i j with h | h
  · have := mono i j h
    omega
  · have := mono j i h
    omega

abbrev Layout := List Nat → List (List Nat)

variable {α β σ τ : Type}

def groups (layout : Layout) (key : α → Nat) (xs : List α) : List (List α) :=
  (layout (xs.map key)).map fun bucket => bucket.filterMap fun i => xs[i]?

private theorem read_map (f : α → β) (xs : List α) (bucket : List Nat) :
    (bucket.filterMap fun i => (xs.map f)[i]?) =
      (bucket.filterMap fun i => xs[i]?).map f := by
  induction bucket with
  | nil => rfl
  | cons i rest ih =>
    rw [List.filterMap_cons, List.filterMap_cons, List.getElem?_map, ih]
    cases xs[i]? <;> rfl

/-- Hash with the old key; keep the compact payload in the table. -/
theorem groups_map (layout : Layout) (key : β → Nat) (rename : α → β) (xs : List α) :
    groups layout key (xs.map rename) =
      (groups layout (key ∘ rename) xs).map (List.map rename) := by
  simp only [groups, List.map_map]
  exact List.map_congr_left fun bucket _ => read_map rename xs bucket

/-- The state can include a remaining budget, partial plans and a
stop flag. The hypothesis relates one group, even on early exit. -/
theorem scan_exact (layout : Layout) (key : β → Nat) (rename : α → β)
    (state : σ → τ) (step : σ → List α → σ) (old : τ → List β → τ)
    (agree : ∀ s bucket, state (step s bucket) = old (state s) (bucket.map rename))
    (xs : List α) (s : σ) :
    state ((groups layout (key ∘ rename) xs).foldl step s) =
      (groups layout key (xs.map rename)).foldl old (state s) := by
  rw [groups_map]
  generalize groups layout (key ∘ rename) xs = buckets
  induction buckets generalizing s with
  | nil => rfl
  | cons b bs ih =>
    rw [List.map_cons, List.foldl_cons, List.foldl_cons, ih, agree]

end Yulang.JoinOrder
