import Yulang.StructuralBatchShape

/-! Coverage of the homogeneous cases of the structural batch classifier. -/
namespace Yulang.StructuralDecisions.Batch

open SignedStructural
variable {d : Nat} {K : Type u}
local notation "T" => Ty d K

private theorem map_all {α β γ δ : Type u} {f : α → Option β} {g : List β → γ}
    {c : γ → δ} {xs : List α} (ok : ∀ x ∈ xs, ∃ y, f x = some y) :
    ∃ ps, (xs.mapM f).map (fun rest => c (g rest)) = some (c ps) := by
  suffices ∃ ys, xs.mapM f = some ys by
    obtain ⟨ys, h⟩ := this
    exact ⟨g ys, by rw [h]; rfl⟩
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    obtain ⟨y, head⟩ := ok x (by simp)
    obtain ⟨ys, tail⟩ := ih (fun a ha => ok a (List.mem_cons_of_mem _ ha))
    exact ⟨y :: ys, by rw [List.mapM_cons, head, tail]; rfl⟩

theorem shape_of_pair {xs : List T} (h : xs ≠ [])
    (all : ∀ x ∈ xs, ∃ a b, x = .pair a b) :
    ∃ ps, shape xs = some (.pair ps) := by
  obtain _ | ⟨x, xs⟩ := xs
  · contradiction
  obtain ⟨a, b, rfl⟩ := all x (by simp)
  rw [shape]
  apply map_all
  intro x hx
  obtain ⟨l, r, rfl⟩ := all x (List.mem_cons_of_mem _ hx)
  exact ⟨(l, r), rfl⟩

theorem shape_of_tag (i : Nat) {xs : List T} (h : xs ≠ [])
    (all : ∀ x ∈ xs, ∃ a, x = .variant i a) :
    ∃ ts, shape xs = some (.tag i ts) := by
  obtain _ | ⟨x, xs⟩ := xs
  · contradiction
  obtain ⟨a, rfl⟩ := all x (by simp)
  rw [shape]
  apply map_all
  intro x hx
  obtain ⟨t, rfl⟩ := all x (List.mem_cons_of_mem _ hx)
  refine ⟨t, ?_⟩
  change (if i = i then some t else none) = some t
  simp

theorem shape_of_arrow {xs : List T} (h : xs ≠ [])
    (all : ∀ x ∈ xs, ∃ a r b s, x = .arrow a r b s) :
    ∃ ps, shape xs = some (.arrow ps) := by
  obtain _ | ⟨x, xs⟩ := xs
  · contradiction
  obtain ⟨a, r, b, s, rfl⟩ := all x (by simp)
  rw [shape]
  apply map_all
  intro x hx
  obtain ⟨l, u, t, v, rfl⟩ := all x (List.mem_cons_of_mem _ hx)
  exact ⟨(l, u, t, v), rfl⟩

theorem shape_of_base (b : Inference.Base) {xs : List T} (h : xs ≠ [])
    (all : ∀ x ∈ xs, x = .base b) :
    ∃ n, shape xs = some (.base b n) := by
  obtain _ | ⟨x, xs⟩ := xs
  · contradiction
  obtain rfl := all x (by simp)
  rw [shape]
  generalize 1 = n
  replace all : ∀ x ∈ xs, x = .base b := fun y hy => all y (List.mem_cons_of_mem _ hy)
  clear h
  induction xs generalizing n with
  | nil => exact ⟨n, rfl⟩
  | cons x xs ih =>
    obtain rfl := all x (by simp)
    specialize ih (n + 1) (fun y hy => all y (List.mem_cons_of_mem _ hy))
    cases b <;> exact ih

end Yulang.StructuralDecisions.Batch
