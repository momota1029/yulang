import Std

/-! Index alignment and algebra for resampling statistics. -/
namespace Yulang.Statistics.Resampling

-- A shared vector of sampled indices preserves each original pair,
-- including multiplicity. The assertion allows non-numeric labels.
theorem aligned (x : I → X) (y : I → Y) (ids : List I) :
    (ids.map x).zip (ids.map y) = ids.map (fun i => (x i, y i)) := by
  induction ids with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem moving (n width start offset : Nat)
    (fits : start + width ≤ n) (inside : offset < width) :
    start + offset < n := by omega

theorem circular (n start offset : Nat) (nonempty : 0 < n) :
    (start + offset) % n < n := Nat.mod_lt _ nonempty

-- An exactly enumerated distribution includes the observed statistic
-- itself, once per allocation that yields it.
theorem observed (extreme : α → Bool) (x : α) (tail : List α)
    (counts : extreme x = true) :
    (List.filter extreme (x :: tail)).length = (tail.filter extreme).length + 1 := by
  simp [counts]

variable {R : Type} [Lean.Grind.CommRing R]

-- Simultaneously swapping any subset of pairs twice restores the inputs.
theorem swap (change : I → Bool) (x : I → X × X) :
    (fun i => let p := if change i then (x i).swap else x i
              if change i then p.swap else p) = x := by
  funext i
  cases change i <;> simp

theorem reflect (estimate endpoint : R) :
    estimate + (estimate - (estimate + (estimate - endpoint))) = endpoint := by grind

-- Average of jackknife pseudovalues, using the average leave-one-out
-- statistic and the original statistic.
theorem corrected (n estimate leaveMean : R) :
    n*estimate-(n-1)*leaveMean = estimate-(n-1)*(leaveMean-estimate) := by grind

-- The bias/acceleration correction to a normal quantile vanishes when
-- both corrections are zero. inv represents the reciprocal denominator.
theorem unadjusted (z z₀ a inv : R) (centered : z₀ = 0) (symmetric : a = 0)
    (inverse : inv * (1 - a*(z₀+z)) = 1) :
    z₀ + (z₀+z)*inv = z := by
  subst z₀ a
  grind

namespace PartialShuffle

-- Only the prefix [0,n) is active. Selecting position j fills its place
-- with the previous last element, then shortens this prefix by one.
def move (pool : Nat → Nat) (n j i : Nat) :=
  if i = j then pool (n-1) else pool i

def picks (pool : Nat → Nat) (n : Nat) : List Nat → List Nat
  | [] => []
  | j :: js => pool j :: picks (move pool n j) (n-1) js

-- An unset position denotes itself. Keep only the most recent assignment
-- for each key on lookup. The history bounds the number of occupied keys.
abbrev Changes := List (Nat × Nat)

def readPos : Changes → Nat → Nat
  | [], i => i
  | (k,v) :: rest, i => if i = k then v else readPos rest i

def partialPicks (ms : Changes) (n : Nat) : List Nat → List Nat × Changes
  | [] => ([], ms)
  | j :: js =>
    let t := partialPicks ((j, readPos ms (n-1)) :: ms) (n-1) js
    (readPos ms j :: t.1, t.2)

theorem same_picks (ms : Changes) (n : Nat) (js : List Nat) :
    (partialPicks ms n js).1 = picks (readPos ms) n js ∧
    (partialPicks ms n js).2.length = ms.length + js.length := by
  induction js generalizing ms n with
  | nil => simp [partialPicks, picks]
  | cons j js ih =>
    obtain ⟨values, size⟩ := ih ((j, readPos ms (n-1)) :: ms) (n-1)
    simp only [partialPicks, picks, values, size, List.length_cons]
    exact ⟨rfl, by omega⟩

def valid (n : Nat) : List Nat → Prop
  | [] => True
  | j :: js => j < n ∧ valid (n-1) js

private theorem in_prefix (pool : Nat → Nat) (n : Nat) (js : List Nat) (v : Nat)
    (ok : valid n js) (h : v ∈ picks pool n js) : ∃ i < n, pool i = v := by
  induction js generalizing pool n with
  | nil => simp [picks] at h
  | cons j js ih =>
    obtain ⟨hj, rest⟩ := ok
    rcases List.mem_cons.mp h with hv | hv
    · exact ⟨j, hj, hv.symm⟩
    obtain ⟨i, hi, eq⟩ := ih (move pool n j) (n-1) rest hv
    unfold move at eq
    split at eq
    · exact ⟨n-1, by omega, eq⟩
    · exact ⟨i, by omega, eq⟩

theorem distinct (pool : Nat → Nat) (n : Nat) (js : List Nat)
    (ok : valid n js)
    (inj : ∀ i < n, ∀ k < n, pool i = pool k → i = k) :
    (picks pool n js).Nodup := by
  induction js generalizing pool n with
  | nil => simp [picks]
  | cons j js ih =>
    obtain ⟨hj, rest⟩ := ok
    rw [picks, List.nodup_cons]
    constructor
    · intro h
      obtain ⟨i, hi, eq⟩ := in_prefix _ _ _ _ rest h
      unfold move at eq
      split at eq
      · have := inj (n-1) (by omega) j hj eq
        omega
      · have := inj i (by omega) j hj eq
        omega
    · apply ih _ _ rest
      intro i hi k hk eq
      unfold move at eq
      split at eq <;> split at eq
      · omega
      · have := inj (n-1) (by omega) k (by omega) eq
        omega
      · have := inj i (by omega) (n-1) (by omega) eq
        omega
      · exact inj i (by omega) k (by omega) eq

theorem without_replacement (n : Nat) (js : List Nat) (ok : valid n js) :
    (partialPicks [] n js).1.Nodup := by
  rw [(same_picks [] n js).1]
  exact distinct _ n js ok (fun _ _ _ _ h => h)

end PartialShuffle

end Yulang.Statistics.Resampling
