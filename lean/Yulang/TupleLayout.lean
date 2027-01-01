import Std

/-!
The keys of a nonempty product map are distinct. The largest key
determines whether every position up to the map's length is present.
No condition on the data stored at each key is needed.
-/
namespace Yulang.UnifiedInference.PendingTuple.Layout

inductive Key where
  | index (i : Nat)
  | name (label : String)

def Le : Key → Key → Prop
  | .index i, .index j => i ≤ j
  | .index _, .name _ => True
  | .name _, .index _ => False
  | .name a, .name b => a ≤ b

private theorem cover {α : Type} {xs ys : List α} (distinct : xs.Nodup)
    (same : xs.length = ys.length) (included : xs ⊆ ys) : ys ⊆ xs := by
  intro k hk
  by_cases h : k ∈ xs
  · exact h
  have larger := List.nodup_cons.mpr ⟨h, distinct⟩
  have bound := larger.length_le_of_subset (l₂ := ys) (by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · exact hk
    · exact included h)
  simp [same] at bound
  omega

/-- The maximum is a member of the map, so the empty case is excluded.
    A gap or a named key rules out the same fast path. -/
theorem max_iff (keys : List Key) (last : Key) (distinct : keys.Nodup)
    (member : last ∈ keys) (upper : ∀ key ∈ keys, Le key last) :
    last = .index (keys.length - 1) ↔ ∀ i < keys.length, Key.index i ∈ keys := by
  let indices := (List.range keys.length).map Key.index
  have size : indices.length = keys.length := by simp [indices]
  have positive := List.length_pos_of_mem member
  constructor
  · rintro rfl
    have included : keys ⊆ indices := by
      intro k hk
      have bound := upper k hk
      cases k with
      | name => exact False.elim bound
      | index i =>
        change i ≤ keys.length - 1 at bound
        exact List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩
    intro i hi
    exact cover distinct size.symm included (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
  · intro dense
    have unique : indices.Nodup :=
      List.pairwise_map.mpr (List.nodup_range.imp (fun h eq => h (Key.index.inj eq)))
    have included : indices ⊆ keys := by
      intro k hk
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hk
      exact dense i (List.mem_range.mp hi)
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (cover unique size included member)
    have lower : keys.length - 1 ≤ i := upper _ (dense _ (by omega))
    have bound := List.mem_range.mp hi
    exact congrArg Key.index (by omega)

end Yulang.UnifiedInference.PendingTuple.Layout
