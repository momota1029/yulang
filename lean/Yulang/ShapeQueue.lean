/-! Shape unification starts with a fixed list of equations. Each successful
merge may generate further equations, in order. A failure stops the pass.
The state includes any observable choices of representatives and diagnostics.

The first list can be a read-only iterator over the original flow edges or
a filtered subsequence. Only generated equations need a separate FIFO.
This lemma concerns queue order, not the correctness of the merge itself. -/
namespace Yulang.ShapeQueue

variable {State Equation : Type}
  (merge : State → Equation → Option (State × List Equation))

/-- Process a single FIFO, observing up to the supplied number of steps.
The residual queue is part of the observation. -/
def queued : Nat → State → List Equation → Option (State × List Equation)
  | 0, state, pending => some (state, pending)
  | _ + 1, state, [] => some (state, [])
  | n + 1, state, eq :: rest =>
    match merge state eq with
    | none => none
    | some (next, children) => queued n next (rest ++ children)

/-- Consume the read-only prefix before draining the generated equations. -/
def streamed : Nat → State → List Equation → List Equation → Option (State × List Equation)
  | 0, state, initial, generated => some (state, initial ++ generated)
  | n + 1, state, [], generated => queued merge (n + 1) state generated
  | n + 1, state, eq :: rest, generated =>
    match merge state eq with
    | none => none
    | some (next, children) => streamed n next rest (generated ++ children)

private theorem order (xs ys zs : List Equation) :
    xs ++ (ys ++ zs) = (xs ++ ys) ++ zs := by
  induction xs with
  | nil => rfl
  | cons x _ ih => exact congrArg (List.cons x) ih

theorem equivalent (n : Nat) (state : State) (initial generated : List Equation) :
    streamed merge n state initial generated = queued merge n state (initial ++ generated) := by
  induction n generalizing state initial generated with
  | zero => rfl
  | succ n ih =>
    cases initial with
    | nil => rfl
    | cons eq rest =>
      simp only [streamed, List.cons_append, queued]
      cases merge state eq with
      | none => rfl
      | some result =>
        rcases result with ⟨next, children⟩
        exact (ih next rest (generated ++ children)).trans
          (congrArg (queued merge n next) (order rest generated children))

end Yulang.ShapeQueue

/-! One incoming default at a scalar leaf has no child equations.
For its destination, only the position between initial predecessors
and generated ones matters. Preserve first occurrences, including
duplicates that cross that boundary. -/
namespace Yulang.ShapeQueue

-- The proof works for any decision procedure for membership.
variable [mem : ∀ (x : Nat) (xs : List Nat), Decidable (x ∈ xs)]

def remember (seen : List Nat) (x : Nat) : List Nat :=
  if x ∈ seen then seen else seen ++ [x]

private theorem start (x : Nat) : remember [] x = [x] := by
  rw [remember, ite_eq_right (fun h => nomatch h)]
  rfl

private theorem covered (seen xs : List Nat) (x : Nat) (h : x ∈ seen ∨ x ∈ xs) :
    x ∈ xs.foldl remember seen := by
  induction xs generalizing seen with
  | nil => exact h.elim id fun h => nomatch h
  | cons y ys ih =>
    apply ih
    unfold remember
    by_cases hy : y ∈ seen
    · rw [ite_eq_left hy]
      rcases h with hx | hx
      · exact .inl hx
      cases hx with
      | head => exact .inl hy
      | tail _ ht => exact .inr ht
    · rw [ite_eq_right hy]
      rcases h with hx | hx
      · exact .inl (List.mem_append_left _ hx)
      cases hx with
      | head => exact .inl (List.mem_append_right _ (.head _))
      | tail _ ht => exact .inr ht

private theorem stable (p : Nat) (seen xs : List Nat)
    (hp : p ∈ seen) (h : ∀ x ∈ xs, x = p) : xs.foldl remember seen = seen := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (.head _)
    subst x
    change xs.foldl remember (remember seen p) = _
    rw [remember, ite_eq_left hp]
    exact ih fun y hy => h y (.tail _ hy)

private theorem boundary (seen first rest : List Nat) :
    (first ++ rest).foldl remember seen = rest.foldl remember (first.foldl remember seen) := by
  induction first generalizing seen with
  | nil => rfl
  | cons x xs ih => exact ih (remember seen x)

omit mem in
private theorem only {y p : Nat} (h : y ∈ [p]) : y = p := by
  cases h with
  | head => rfl
  | tail _ h => nomatch h

def replay (first : Bool) (prior : List Nat) (x : Nat) : List Nat :=
  if x ∈ prior then prior else if first then prior ++ [x] else x :: prior

theorem oneDefault (initial generated : List Nat) (x : Nat)
    (short : ((initial ++ generated).foldl remember []).length ≤ 1) :
    replay (!initial.isEmpty) ((initial ++ generated).foldl remember []) x =
      (initial ++ x :: generated).foldl remember [] := by
  have all (y : Nat) (hy : y ∈ initial ++ generated) :=
    covered [] (initial ++ generated) y (.inr hy)
  cases he : (initial ++ generated).foldl remember [] with
  | nil =>
    rw [he] at all
    cases initial with
    | nil =>
      cases generated with
      | nil =>
        unfold replay
        rw [ite_eq_right (fun h => nomatch h)]
        exact (start x).symm
      | cons y _ => nomatch all y (.head _)
    | cons y _ => nomatch all y (.head _)
  | cons p rest =>
    rw [he] at short all
    have hr := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ short))
    subst rest
    have hh : ∀ y ∈ initial ++ generated, y = p := fun y h => only (all y h)
    have hg : ∀ y ∈ generated, y = p :=
      fun y h => hh y (List.mem_append_right _ h)
    cases initial with
    | nil =>
      cases generated with
      | nil => contradiction
      | cons y ys =>
        have hy := hg y (.head _)
        subst y
        have ht : ∀ z ∈ ys, z = p := fun z h => hg z (.tail _ h)
        change replay false [p] x = ys.foldl remember (remember (remember [] x) p)
        rw [start]
        unfold replay remember
        by_cases hx : x = p
        · subst x
          have mem : p ∈ [p] := .head _
          rw [ite_eq_left mem, ite_eq_left mem]
          exact (stable p [p] ys (.head _) ht).symm
        · rw [ite_eq_right (fun h => hx (only h)), ite_eq_right (fun h => hx (only h).symm)]
          exact (stable p [x,p] ys (.tail _ (.head _)) ht).symm
    | cons y ys =>
      have hy := hh y (.head _)
      subst y
      have ht : ∀ z ∈ ys, z = p := fun z h => hh z (.tail _ (List.mem_append_left _ h))
      have hi : (p :: ys).foldl remember [] = [p] := by
        change ys.foldl remember (remember [] p) = [p]
        rw [start]
        exact stable p [p] ys (.head _) ht
      rw [boundary, hi]
      change replay true [p] x = generated.foldl remember (remember [p] x)
      unfold replay remember
      by_cases hx : x ∈ [p]
      · rw [ite_eq_left hx, ite_eq_left hx]
        exact (stable p [p] generated (.head _) hg).symm
      · rw [ite_eq_right hx, ite_eq_right hx]
        exact (stable p [p,x] generated (.head _) hg).symm

end Yulang.ShapeQueue
