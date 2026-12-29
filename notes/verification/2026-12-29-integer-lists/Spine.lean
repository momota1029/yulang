import Std

/- The visible suffix is inserted back to front. A nonzero reference is
   one past a pair holding a head and an older reference. The zero
   reference never selects a cell. -/
namespace Spine
variable {α β : Type}

def cells (xs : List α) := xs.reverse

theorem empty (xs : List α) : (cells xs).length = 0 ↔ xs = [] := by
  simp [cells]

theorem split (x : α) (xs : List α) :
    cells (x :: xs) = cells xs ++ [x] ∧ (cells (x :: xs)).length = (cells xs).length + 1 := by
  simp [cells]

theorem bounds {header n i : Nat} (pos : 0 < i) (within : i ≤ n) :
    let stop := header + 2 * i
    header ≤ stop - 2 ∧ stop - 1 < header + 2 * n ∧ i - 1 < i := by
  dsimp
  omega

def walk (done : β) (step : α → β → β) : List α → β
  | [] => done
  | x :: xs => step x (walk done step xs)

def readBack (done : β) (step : α → β → β) (store : List α) :=
  store.foldl (fun b x => step x b) done

theorem same (done : β) (step : α → β → β) (xs : List α) :
    readBack done step (cells xs) = walk done step xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [(split x xs).1]
    unfold readBack at *
    rw [List.foldl_append]
    change step x _ = step x _
    rw [ih]

/-- No reload is necessary if the step ignores the continuation.
    The next window supplies exactly that continuation when needed. -/
theorem reload (done : β) (step : α → β → β) (xs ys : List α) :
    readBack (walk done step ys) step (cells xs) = walk done step (xs ++ ys) := by
  rw [same]
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa [walk] using congrArg (step x) ih

theorem progress {start total room : Nat} (h : start < total) (pos : 0 < room) :
    let stop := min total (start + room)
    start < stop ∧ stop ≤ total ∧ stop - start ≤ room := by
  dsimp
  omega

theorem abandon (ordinary : β) (attempt : Option β)
    (ok : ∀ b, attempt = some b → b = ordinary) :
    attempt.getD ordinary = ordinary := by
  cases h : attempt with
  | none => rfl
  | some b => exact ok b h

#print axioms empty
#print axioms split
#print axioms bounds
#print axioms same
#print axioms reload
#print axioms progress
#print axioms abandon

end Spine
