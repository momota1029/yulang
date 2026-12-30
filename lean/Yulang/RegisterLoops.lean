import Std

/-! §3c.2 and §5.2. A checked iteration has an immutable input and may
publish a successor only on normal completion. A guard failure keeps the
first uncommitted item and the corresponding program state together.
The reference step may also cut the traversal and carry arbitrary effects. -/
namespace Yulang.RegisterLoops

-- Signed division in the register machine truncates towards zero.
-- The reference handles zero and the single overflowing quotient.
def checked (a b : Int64) : Option (Int64 × Int64) :=
  if b = 0 ∨ (a = Int64.minValue ∧ b = -1) then none
  else some (a / b, a % b)

theorem division (a b q r : Int64) (ok : checked a b = some (q, r)) :
    b ≠ 0 ∧ q.toInt = a.toInt.tdiv b.toInt ∧ r.toInt = a.toInt.tmod b.toInt := by
  unfold checked at ok
  split at ok
  · contradiction
  · next guard =>
    have nz : b ≠ 0 := fun h => guard (.inl h)
    cases ok
    refine ⟨nz, ?_, Int64.toInt_mod ..⟩
    by_cases h : a = Int64.minValue
    · exact Int64.toInt_div_of_ne_right _ _ (fun h' => guard (.inr ⟨h, h'⟩))
    · exact Int64.toInt_div_of_ne_left _ _ h

theorem miss (a b : Int64) :
    checked a b = none ↔ b = 0 ∨ (a = Int64.minValue ∧ b = -1) := by
  unfold checked
  split <;> simp_all

-- A stored suffix is observed through its own origin. A different
-- holder (including a packet) continues to refer to the input list.
theorem suffix {α : Type} (xs : List α) (skip i : Nat) (x : α) :
    (xs.drop skip).set i x = (xs.set (skip + i) x).drop skip :=
  List.set_drop

theorem indexed {α : Type} (xs : List α) (x : α) (i j : Nat) (inRange : i < xs.length) :
    (xs.set i x)[j]? = if i = j then some x else xs[j]? := by
  split
  · next h => subst j; exact List.getElem?_set_self inRange
  · next h => exact List.getElem?_set_ne h

-- At cursor i the direct field window is precisely the result of
-- unpacking the same row of a rectangular list of literal tuples.
theorem literal_fields {α : Type} (rows : List (List α)) (width i : Nat) (row : List α)
    (rect : ∀ r ∈ rows, r.length = width) (atRow : rows[i]? = some row) :
    (rows.flatten.drop (i * width)).take width = row := by
  induction rows generalizing i with
  | nil => simp at atRow
  | cons r rs ih =>
    have len := rect r (by simp)
    rw [List.flatten_cons]
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at atRow
      rw [Nat.zero_mul, List.drop_zero, ← len, List.take_left, atRow]
    | succ i =>
      have rest : ∀ t ∈ rs, t.length = width := fun t h => rect t (by simp [h])
      rw [Nat.succ_mul, Nat.add_comm, ← len, ← List.drop_drop, List.drop_left, len]
      exact ih i rest (by simpa using atRow)

section
variable {State Item Answer : Type}

-- A cut can include an error, an operation and its continuation, or a
-- local exit. A published iteration cannot produce any of them.
def run (step : State → Item → Except Answer State) (s : State) :
    List Item → Except Answer State
  | [] => .ok s
  | x :: xs => match step s x with
    | .error e => .error e
    | .ok t => run step t xs

def advance (tryStep : State → Item → Option State) :
    Nat → State → List Item → State × List Item
  | 0, s, xs => (s, xs)
  | _ + 1, s, [] => (s, [])
  | fuel + 1, s, x :: xs => match tryStep s x with
    | none => (s, x :: xs)
    | some t => advance tryStep fuel t xs

theorem resume (step : State → Item → Except Answer State)
    (tryStep : State → Item → Option State)
    (sound : ∀ s x t, tryStep s x = some t → step s x = .ok t)
    (fuel : Nat) (s : State) (items : List Item) :
    let saved := advance tryStep fuel s items
    run step saved.1 saved.2 = run step s items := by
  induction fuel generalizing s items with
  | zero => rfl
  | succ n ih =>
    cases items with
    | nil => rfl
    | cons x xs =>
      simp only [advance]
      cases h : tryStep s x with
      | none => rfl
      | some t => simpa only [run, sound s x t h] using ih t xs
end

end Yulang.RegisterLoops
