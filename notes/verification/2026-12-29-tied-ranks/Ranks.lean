import Std

/-! Two sweeps use the same array. Once an offset is written, no
    other position in the permutation can change it. -/
namespace TiedRanks

def write (a : Nat → Nat) (i x : Nat) : Nat → Nat :=
  fun j => if i = j then x else a j

def sweep (dest : Nat → Nat) (f : Nat → Nat → Nat)
    (input : Nat → Nat) (steps : List Nat) : Nat → Nat :=
  steps.foldl (fun a i => write a (dest i) (f i (a (dest i)))) input

theorem assigned (dest : Nat → Nat) (separate : ∀ i j, dest i = dest j → i = j)
    (f : Nat → Nat → Nat) (input : Nat → Nat)
    (steps : List Nat) (unique : steps.Nodup) (k : Nat) :
    sweep dest f input steps (dest k) =
      if k ∈ steps then f k (input (dest k)) else input (dest k) := by
  induction steps generalizing input with
  | nil => simp [sweep]
  | cons i rest ih =>
    obtain ⟨fresh, nodup⟩ := List.nodup_cons.mp unique
    change sweep dest f (write input (dest i) (f i (input (dest i)))) rest (dest k) = _
    rw [ih _ nodup]
    by_cases h : k = i
    · subst k
      simp [fresh, write]
    · have ne : dest i ≠ dest k := fun e => h (separate i k e).symm
      simp [h, write, ne]

theorem doubled (dest : Nat → Nat) (separate : ∀ i j, dest i = dest j → i = j)
    (first last input : Nat → Nat) (steps : List Nat) (unique : steps.Nodup)
    (k : Nat) (hk : k ∈ steps) :
    let lows := sweep dest (fun i _ => first i) input steps
    sweep dest (fun i lo => 2 + lo + last i) lows steps.reverse (dest k) =
      2 + first k + last k := by
  dsimp only
  rw [assigned dest separate _ _ steps.reverse ((List.reverse_perm steps).symm.nodup unique)]
  simp [hk, assigned dest separate _ _ steps unique]

#print axioms assigned
#print axioms doubled
end TiedRanks

/-- When the backwards pass consumes the first item in a run, the preceding
    run ends immediately before it. No value of that register is needed
    after position zero. -/
theorem TiedRanks.boundary (lo j hi : Nat) (h : lo ≤ j) :
    (if j == lo then (j : Int) - 1 else hi) =
      (if lo < j then (hi : Int) else (lo : Int) - 1) := by
  by_cases e : j = lo
  · simp [e]
  · simp [e, show lo < j by omega]

#print axioms TiedRanks.boundary
