import Yulang.BiocSparse

/-!
Streaming numeric rows. Input decoding, errors, rounding and the
realization of the algebra by the script engine are not modeled.
-/
namespace Yulang.BiocFiles

open BiocSparse

variable {A B : Type}

-- Each completed batch or final short batch consumes the same prefix.
-- At every point the parameter i denotes the first original row of
-- the next block, even if its width differs from its predecessors.
def scan (step : B → Nat → A → B) : B × Nat → A → B × Nat
  | (z,i), x => (step z i x, i+1)

theorem next_index (step : B → Nat → A → B) (xs : List A) (z : B) (i : Nat) :
    (xs.foldl (scan step) (z,i)).2 = i + xs.length := by
  induction xs generalizing z i with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, scan, ih, List.length_cons]
    omega

theorem indexed_blocks (step : B → Nat → A → B) (parts : List (List A)) (z : B) (i : Nat) :
    parts.foldl (fun s xs => ((xs.foldl (scan step) s).1, s.2 + xs.length)) (z,i) =
      parts.flatten.foldl (scan step) (z,i) := by
  induction parts generalizing z i with
  | nil => rfl
  | cons xs parts ih =>
    rw [List.foldl_cons, ← next_index step xs z i,
      List.flatten_cons, List.foldl_append]
    cases h : xs.foldl (scan step) (z,i)
    exact ih _ _

variable {K : Type} [Lean.Grind.CommRing K]

-- Column 0 is the intercept. The first row of an upper triangular
-- reduction carries the means multiplied by its leading coefficient.
def subtract (c x : Nat → K) (j : Nat) : K := x j - x 0 * c j

theorem centered_gram (xs : List (Nat → K)) (i j : Nat) (c : Nat → K) :
    gram i j (xs.map (subtract c)) =
      gram i j xs - c i * gram 0 j xs - c j * gram i 0 xs + c i * c j * gram 0 0 xs := by
  induction xs with
  | nil => simp only [List.map_nil, gram]; grind
  | cons x xs ih => simp only [List.map_cons, gram, ih, subtract]; grind

theorem zero_first (xs : List (Nat → K)) (i : Nat) (h : ∀ x ∈ xs, x 0 = 0) :
    gram 0 i xs = 0 ∧ gram i 0 xs = 0 := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨hx,hs⟩ := List.forall_mem_cons.mp h
    obtain ⟨left,right⟩ := ih hs
    simp only [gram, hx, left, right]
    grind

theorem intercept_mean (xs tail : List (Nat → K)) (top : Nat → K) (i : Nat) (a : K)
    (iso : ∀ i j, gram i j xs = gram i j (top :: tail))
    (zeros : ∀ x ∈ tail, x 0 = 0) (h : top i = top 0 * a) :
    gram 0 i xs = gram 0 0 xs * a := by
  rw [iso, iso 0 0, gram, gram, (zero_first tail i zeros).1, (zero_first tail 0 zeros).1]
  grind

theorem remove_intercept (xs tail : List (Nat → K)) (top : Nat → K) (i j : Nat) (c : Nat → K)
    (iso : ∀ i j, gram i j xs = gram i j (top :: tail))
    (zeros : ∀ x ∈ tail, x 0 = 0)
    (hi : top i = top 0 * c i) :
    gram i j (xs.map (subtract c)) = gram i j tail := by
  rw [centered_gram, iso i j, iso 0 j, iso i 0, iso 0 0]
  simp only [gram, (zero_first tail i zeros).2, (zero_first tail j zeros).1,
    (zero_first tail 0 zeros).1]
  grind

theorem scale_columns (xs : List (Nat → K)) (i j : Nat) (f : Nat → K) :
    gram i j (xs.map fun x k => x k * f k) = gram i j xs * f i * f j := by
  induction xs with
  | nil => simp only [List.map_nil, gram]; grind
  | cons x xs ih => simp only [List.map_cons, gram, ih]; grind

end Yulang.BiocFiles
