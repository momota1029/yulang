import Std

/-!
The current subtree and the continuation rebuilding its ancestors represent
a private edit. One frame closes over all unchanged fields and the output
tag, which may differ from the input tag. A failed check has no effect.

The execution of each accepted instruction, depth accounting and isolation
of the writable path in the Rust VM remain obligations of the implementation.
-/
namespace Yulang.PrivateTree

inductive Step (Tree State : Type) where
  | miss
  | done (answer : Tree)
  | child (next : State) (subtree : Tree) (parent : Tree → Tree)

variable {Tree State Key Item : Type}
variable (inspect : Key → State → Tree → Step Tree State)

/-- Depth and caller information travel in State. Fuel separately limits
the number of visits the optimization will attempt, including the base. -/
def rebuild (key : Key) : Nat → State → Tree → Option Tree
  | 0, _, _ => none
  | fuel + 1, s, t =>
    match inspect key s t with
    | .miss => none
    | .done answer => some answer
    | .child next sub parent => (rebuild key fuel next sub).map parent

/-- The continuation describes the value obtained by filling the current
slot in the private root. Only the selected child remains to be updated. -/
def descend (key : Key) : Nat → State → Tree → (Tree → Tree) → Option Tree
  | 0, _, _, _ => none
  | fuel + 1, s, t, close =>
    match inspect key s t with
    | .miss => none
    | .done answer => some (close answer)
    | .child next sub parent => descend key fuel next sub (close ∘ parent)

theorem path (key : Key) (fuel : Nat) (s : State) (t : Tree) (close : Tree → Tree) :
    descend inspect key fuel s t close = (rebuild inspect key fuel s t).map close := by
  induction fuel generalizing s t close with
  | zero => rfl
  | succ fuel ih =>
    cases h : inspect key s t <;> simp [descend, rebuild, h, ih, Option.map_map]

variable {M : Type → Type} [Monad M] [LawfulMonad M]
variable (call : Key → State → Tree → M Tree)

/-- No condition is imposed on the ordinary call when inspection fails. -/
structure Valid : Prop where
  done : ∀ k s t answer, inspect k s t = .done answer → call k s t = pure answer
  child : ∀ k s t next sub parent, inspect k s t = .child next sub parent →
    call k s t = (call k next sub >>= fun y => pure (parent y))

theorem success (valid : Valid inspect call) (k : Key) (fuel : Nat) (s : State)
    (t y : Tree) (ok : rebuild inspect k fuel s t = some y) :
    call k s t = pure y := by
  induction fuel generalizing s t y with
  | zero => cases ok
  | succ fuel ih =>
    cases h : inspect k s t with
    | miss => simp [rebuild, h] at ok
    | done answer =>
      simp only [rebuild, h, Option.some.injEq] at ok
      exact ok ▸ valid.done k s t answer h
    | child next sub parent =>
      cases child : rebuild inspect k fuel next sub with
      | none => simp [rebuild, h, child] at ok
      | some z =>
        simp only [rebuild, h, child, Option.map_some, Option.some.injEq] at ok
        rw [valid.child k s t next sub parent h, ih next sub z child, pure_bind, ok]

variable (key : Item → Option Key) (fuel : Nat) (start : State)

def edit (t : Tree) (x : Item) : Option Tree :=
  (key x).bind fun k => descend inspect k fuel start t id

/-- Each item starts with fresh fuel and depth state. Even a late failure
restarts the ordinary fold on the original root and the entire input. -/
theorem publish (valid : Valid inspect call) (ordinary : Tree → Item → M Tree)
    (entry : ∀ t x k, key x = some k → ordinary t x = call k start t)
    (seed : Tree) (xs : List Item) :
    (match xs.foldlM (edit inspect key fuel start) seed with
    | none => xs.foldlM ordinary seed
    | some result => pure result) = xs.foldlM ordinary seed := by
  cases outcome : xs.foldlM (edit inspect key fuel start) seed with
  | none => rfl
  | some result =>
    induction xs generalizing seed with
    | nil =>
      simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at outcome
      subst seed
      rfl
    | cons x xs ih =>
      cases hk : key x with
      | none => simp [List.foldlM_cons, edit, hk] at outcome
      | some k =>
        cases step : rebuild inspect k fuel start seed with
        | none => simp [List.foldlM_cons, edit, hk, path, step] at outcome
        | some t =>
          simp [List.foldlM_cons, edit, hk, path, step] at outcome
          rw [List.foldlM_cons, entry seed x k hk, success inspect call valid _ _ _ _ _ step,
            pure_bind]
          exact ih t outcome

#print axioms path
#print axioms success
#print axioms publish

end Yulang.PrivateTree
