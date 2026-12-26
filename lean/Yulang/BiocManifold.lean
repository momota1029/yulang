import Std

/-! Exact local identities used by the neighborhood diagnostics and
    embeddings. Lists of ranks exclude the query and start at one. -/
namespace Yulang.BiocManifold

def loss (k : Nat) (r : List Nat) := (r.map (fun i => i - k)).sum
def outside (k : Nat) (r : List Nat) := (r.filter (fun i => k < i)).length

-- Advance a prefix of neighbors by one. Each old outsider loses one
-- unit of penalty, including an outsider that enters at this step.
theorem advance_loss (k j : Nat) (r : List Nat) :
    loss (k + 1) (r ++ [j]) + outside k r = loss k r + (j - (k + 1)) := by
  have h : loss (k + 1) r + outside k r = loss k r := by
    induction r with
    | nil => simp [loss, outside]
    | cons x xs ih =>
      by_cases hx : k < x <;> simp [loss, outside, hx] at ih ⊢ <;> omega
  simp [loss] at h ⊢
  omega

theorem identical_loss (k : Nat) (r : List Nat) (h : ∀ i ∈ r, i ≤ k) :
    loss k r = 0 := by
  induction r with
  | nil => rfl
  | cons x xs ih =>
    simp at h
    simpa [loss, Nat.sub_eq_zero_of_le h.1] using ih h.2

-- The old prefix contains the new input neighbor exactly when its
-- rank in the output is at most k. The newcomer can also be shared.
theorem advance_shared (k j : Nat) (r : List Nat) :
    ((r ++ [j]).filter (fun i => i ≤ k + 1)).length =
    (r.filter (fun i => i ≤ k)).length +
      (r.filter (fun i => i == k + 1)).length + (if j ≤ k + 1 then 1 else 0) := by
  induction r with
  | nil => by_cases h : j ≤ k + 1 <;> simp [h]
  | cons x xs ih =>
    simp only [List.cons_append, List.filter_cons]
    simp only [beq_iff_eq, decide_eq_true_eq]
    split <;> split <;> split <;> (try simp only [List.length_cons]) <;> omega

-- The k worst ranks n-k .. n-1 give the normalization used by
-- trustworthiness and continuity, where 2*k < n.
theorem worst_loss (n k : Nat) (h : 2*k < n) :
    2 * ((List.range k).map (fun i => n - k + i - k)).sum =
      k * (2*n - 3*k - 1) := by
  have aux (p q : Nat) :
      2 * ((List.range p).map (fun i => q + i)).sum + p = 2*p*q + p*p := by
    induction p with
    | zero => simp
    | succ p ih =>
      rw [List.range_succ, List.map_append, List.sum_append]
      simp
      grind
  have he : (fun i => n - k + i - k) = (fun i => n - 2*k + i) := by
    funext i
    omega
  rw [he]
  have h₁ := aux k (n - 2*k)
  have h₂ : 2*n - 3*k - 1 + 1 = 2*(n - 2*k) + k := by omega
  have h₃ := congrArg (k * ·) h₂
  grind

end Yulang.BiocManifold
