import Std

/-!
Each cell has one identity. Distinct cells can initially hold equal values.
A finite continuation chooses its next edge from a read or a length, carrying
the current array versions. Arithmetic guards and other reasons to abandon
the traversal can select 'retry'. The model assumes valid cell identities,
checked conversion to natural indices and private storage until publication.
It does not model Rust alias analysis, allocation, or instruction selection.
-/
namespace Yulang.LoopMemory

abbrev Bank (α : Type) := Nat → α
abbrev Arrays := Bank (Array Int64)
abbrev Lists := Bank (List Int64)

def put {α} (a : Bank α) (c : Nat) (xs : α) : Bank α :=
  fun i => if i = c then xs else a i

def view (a : Arrays) : Lists := fun c => (a c).toList

private theorem view_put (a : Arrays) (c : Nat) (xs : Array Int64) :
    view (put a c xs) = put (view a) c xs.toList := by
  funext i
  by_cases h : i = c <;> simp [view, put, h]

inductive K where
  | done (answer : Int64)
  | retry
  | read (c i : Nat) (next : Int64 → K)
  | length (c : Nat) (next : Nat → K)
  | store (c i : Nat) (x : Int64) (next : K)
  | push (c : Nat) (x : Int64) (next : K)

def spec (a : Lists) : K → Option (Int64 × Lists)
  | .done x => some (x, a)
  | .retry => none
  | .read c i k => (a c)[i]?.bind fun x => spec a (k x)
  | .length c k => spec a (k (a c).length)
  | .store c i x k =>
      if i < (a c).length then spec (put a c ((a c).set i x)) k else none
  | .push c x k => spec (put a c (a c ++ [x])) k

def run (a : Arrays) : K → Option (Int64 × Arrays)
  | .done x => some (x, a)
  | .retry => none
  | .read c i k => (a c)[i]?.bind fun x => run a (k x)
  | .length c k => run a (k (a c).size)
  | .store c i x k =>
      if h : i < (a c).size then run (put a c ((a c).set i x h)) k else none
  | .push c x k => run (put a c ((a c).push x)) k

theorem refine (a : Arrays) (p : K) :
    (run a p).map (fun (x, b) => (x, view b)) = spec (view a) p := by
  induction p generalizing a with
  | done | retry => rfl
  | read c i k ih =>
    simp only [run, spec, show (view a c)[i]? = (a c)[i]? from Array.getElem?_toList]
    cases (a c)[i]? with
    | none => rfl
    | some x => exact ih x a
  | length c k ih =>
    rw [run, spec, show (view a c).length = (a c).size from Array.length_toList]
    exact ih _ _
  | store c i x k ih =>
    rw [run, spec, show (view a c).length = (a c).size from Array.length_toList]
    split
    · rw [ih, view_put, Array.toList_set]
      rfl
    · rfl
  | push c x k ih =>
    rw [run, spec, ih, view_put, Array.toList_push]
    rfl

-- An old value held in a distinct, read-only cell remains observable.
def untouched (s : Nat) : K → Prop
  | .done _ | .retry => True
  | .read _ _ k | .length _ k => ∀ x, untouched s (k x)
  | .store c _ _ k | .push c _ k => s ≠ c ∧ untouched s k

theorem snapshot {a b : Arrays} {p : K} {x : Int64} {s : Nat}
    (saved : untouched s p) (ok : run a p = some (x, b)) : b s = a s := by
  induction p generalizing a with
  | done => cases ok; rfl
  | retry => contradiction
  | read c i k ih =>
    obtain ⟨v, _, h⟩ := Option.bind_eq_some_iff.mp ok
    exact ih v (saved v) h
  | length c k ih => exact ih _ (saved _) ok
  | store c i v k ih =>
    rw [run] at ok
    split at ok
    · exact (ih saved.2 ok).trans (ite_eq_right saved.1)
    · contradiction
  | push c v k ih =>
    rw [run] at ok
    exact (ih saved.2 ok).trans (ite_eq_right saved.1)

def chain (f : Int64 → K) : K → K
  | .done x => f x
  | .retry => .retry
  | .read c i k => .read c i (fun x => chain f (k x))
  | .length c k => .length c (fun x => chain f (k x))
  | .store c i x k => .store c i x (chain f k)
  | .push c x k => .push c x (chain f k)

def publish (a : Arrays) (p : K) : Arrays :=
  ((run a p).map Prod.snd).getD a

theorem published (a : Arrays) (p : K) :
    view (publish a p) = ((spec (view a) p).map Prod.snd).getD (view a) := by
  rw [← refine, publish]
  cases run a p <;> rfl

-- A successful prefix cannot commit early, even if it updated many cells.
theorem rollback {a b : Arrays} {p : K} {x : Int64} {f : Int64 → K}
    (ok : run a p = some (x, b)) (late : run b (f x) = none) :
    publish a (chain f p) = a := by
  have failure : run a (chain f p) = none := by
    induction p generalizing a with
    | done => cases ok; exact late
    | retry => contradiction
    | read c i k ih =>
      obtain ⟨v, h, rest⟩ := Option.bind_eq_some_iff.mp ok
      rw [chain, run, h]
      exact ih v rest
    | length c k ih => exact ih _ ok
    | store c i v k ih =>
      rw [run] at ok
      rw [chain, run]
      split
      · rename_i h
        simp only [h, ↓reduceDIte] at ok
        exact ih ok
      · rfl
    | push c v k ih => exact ih ok
  simp [publish, failure]

#print axioms refine
#print axioms snapshot
#print axioms published
#print axioms rollback

end Yulang.LoopMemory
