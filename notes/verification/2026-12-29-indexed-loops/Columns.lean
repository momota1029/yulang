import Yulang.RegisterLoops

/-! A bank of list cells. Distinct cells may have shared their contents.
    A failed source or destination lookup publishes no update. -/
namespace LoopColumns
variable {ι α : Type} [DecidableEq ι]

def put (bank : ι → List α) (dst : ι) (i : Nat) (x : α) (id : ι) :=
  if id = dst then (bank dst).set i x else bank id

theorem read (bank : ι → List α) (dst src : ι) (i j : Nat) (x : α)
    (ok : i < (bank dst).length) :
    (put bank dst i x src)[j]? =
      if src = dst ∧ i = j then some x else (bank src)[j]? := by
  by_cases h : src = dst
  · subst src
    simpa [put] using Yulang.RegisterLoops.indexed (bank dst) x i j ok
  · simp [put, h]

def assign (bank : ι → List α) (dst src : ι) (i j : Nat) : Option (ι → List α) := do
  let x ← (bank src)[j]?
  if i < (bank dst).length then some (put bank dst i x) else none

theorem checked (bank : ι → List α) (dst src : ι) (i j : Nat) :
    (assign bank dst src i j).isSome = true ↔
    j < (bank src).length ∧ i < (bank dst).length := by
  by_cases a : j < (bank src).length <;> by_cases b : i < (bank dst).length <;>
    simp [assign, a, b]

/-- A shared lazy range and a materialized column agree at each valid index. -/
theorem range (first : Int) (n i : Nat) :
    ((List.range n).map (fun (j : Nat) => first + j))[i]? =
      if i < n then some (first + i) else none := by
  by_cases h : i < n <;> simp [h]

#print axioms read
#print axioms checked
#print axioms range
end LoopColumns
