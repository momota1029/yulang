import Std

/-! A column has a fixed callee and a fixed remaining depth. Evaluation
may fail. Only the result of a complete traversal can be published. -/
namespace IntegerColumn

abbrev Table := Nat → Int × Int

variable (slot : Int → Nat) (eval : Int → Option Int)

def Valid (t : Table) : Prop :=
  ∀ x, (t (slot x)).1 = x → eval x = some (t (slot x)).2

def store (t : Table) (x y : Int) : Table :=
  fun i => if i = slot x then (x,y) else t i

theorem replace (t : Table) (h : Valid slot eval t) (x y : Int)
    (ok : eval x = some y) : Valid slot eval (store slot t x y) := by
  intro k same
  by_cases e : slot k = slot x
  · have eq : x = k := by simpa [store, e] using same
    subst k
    simpa [store] using ok
  · simp only [store, ite_eq_right e] at same ⊢
    exact h k same

def lookup (t : Table) (x : Int) : Option (Int × Table) :=
  if (t (slot x)).1 = x then some ((t (slot x)).2,t)
  else (eval x).map fun y => (y, store slot t x y)

theorem entry (t : Table) (h : Valid slot eval t) (x y : Int) (u : Table)
    (ok : lookup slot eval t x = some (y,u)) :
    eval x = some y ∧ Valid slot eval u := by
  unfold lookup at ok
  split at ok
  · rename_i eq
    cases ok
    exact ⟨h x eq, h⟩
  · cases a : eval x with
    | none => simp [a] at ok
    | some z =>
      simp only [a, Option.map_some] at ok
      cases ok
      exact ⟨rfl, replace slot eval t h x y a⟩

variable {α : Type} (push : α → Int → Option α)

def run : Table → α → List Int → Option α
  | _, s, [] => some s
  | t, s, x :: xs =>
      (lookup slot eval t x).bind fun p =>
        (push s p.1).bind fun s' => run p.2 s' xs

theorem ordered (xs : List Int) (t : Table) (h : Valid slot eval t) (seed result : α)
    (ok : run slot eval push t seed xs = some result) :
    xs.foldlM (fun s x => (eval x).bind (push s)) seed = some result := by
  induction xs generalizing seed t with
  | nil => exact ok
  | cons x xs ih =>
    rw [run] at ok
    cases e : lookup slot eval t x with
    | none => simp [e] at ok
    | some p =>
      obtain ⟨y,u⟩ := p
      obtain ⟨a,b⟩ := entry slot eval t h x y u e
      cases c : push seed y with
      | none => simp [e, c] at ok
      | some s =>
        simp only [e, Option.bind_some, c] at ok
        simpa [List.foldlM, a, c] using ih u b s ok

theorem vacant (t : Table) (bad : ∀ i, slot (t i).1 ≠ i) : Valid slot eval t := by
  intro x same
  exact False.elim (bad (slot x) (congrArg slot same))

#print axioms replace
#print axioms entry
#print axioms ordered
#print axioms vacant
end IntegerColumn
