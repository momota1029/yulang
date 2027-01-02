import Std

/-!
A node is a comparable binder identity. Positions in the ordered table
are zero-based ordinals. The concrete descending u64 encoding, stability
of node identity, and completeness of the recorded trace are assumptions.
Only table effects of binding operations are modeled.
-/
namespace Yuami.Binders

variable {α : Type}

private theorem atEnd (t : List α) : t ++ [] = t := by
  induction t with
  | nil => rfl
  | cons x xs ih => rw [List.cons_append, ih]

private theorem extend (t : List α) (x : α) (ys : List α) :
    (t ++ [x]) ++ ys = t ++ x :: ys := by
  induction t with
  | nil => rfl
  | cons z zs ih => rw [List.cons_append, List.cons_append, ih]; rfl

private theorem nextSize (t : List α) (x : α) : (t ++ [x]).length = t.length + 1 := by
  induction t with
  | nil => rfl
  | cons z zs ih => rw [List.cons_append, List.length_cons, ih]; rfl

variable [DecidableEq α]

-- Use a direct structural decision for membership to keep this model axiom-free.
private def containsNode (x : α) : (t : List α) → Decidable (x ∈ t)
  | [] => isFalse (fun h => nomatch h)
  | y :: ys =>
    if eq : x = y then isTrue (eq.symm ▸ List.Mem.head _)
    else
      match containsNode x ys with
      | isTrue yes => isTrue (.tail _ yes)
      | isFalse no => isFalse (by
          intro mem
          cases mem with
          | head => exact eq rfl
          | tail _ later => exact no later)

local instance (x : α) (t : List α) : Decidable (x ∈ t) := containsNode x t

def ordinal (x : α) : List α → Nat
  | [] => 0
  | y :: ys => if x = y then 0 else ordinal x ys + 1

theorem stable (x : α) (t suffix : List α) (seen : x ∈ t) :
    ordinal x (t ++ suffix) = ordinal x t := by
  induction t with
  | nil => cases seen
  | cons y ys ih =>
    rw [List.cons_append, ordinal, ordinal]
    by_cases h : x = y
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h]
      cases seen with
      | head => exact (h rfl).elim
      | tail _ later => rw [ih later]

private theorem freshOrdinal (x : α) (t suffix : List α) (fresh : x ∉ t) :
    ordinal x (t ++ x :: suffix) = t.length := by
  induction t with
  | nil => rw [List.nil_append, ordinal, ite_eq_left rfl]; rfl
  | cons y ys ih =>
    have ne : x ≠ y := fun eq => fresh (eq.symm ▸ List.Mem.head _)
    rw [List.cons_append, ordinal, ite_eq_right ne, ih (fun e => fresh (.tail _ e))]
    rfl

/-- Ordinary execution. Return the final table and the result of every bind. -/
def run (t : List α) : List α → List α × List Nat
  | [] => (t, [])
  | x :: xs =>
    if x ∈ t then
      let (table, ids) := run t xs
      (table, ordinal x t :: ids)
    else
      let (table, ids) := run (t ++ [x]) xs
      (table, t.length :: ids)

/-- Record only the first insertion of each previously unseen binder. -/
def additions (t : List α) : List α → List α
  | [] => []
  | x :: xs =>
    if x ∈ t then additions t xs
    else x :: additions (t ++ [x]) xs

def fresh (t : List α) : List α → Bool
  | [] => true
  | x :: xs => if x ∈ t then false else fresh (t ++ [x]) xs

theorem recorded (t trace : List α) : fresh t (additions t trace) = true := by
  induction trace generalizing t with
  | nil => rfl
  | cons x xs ih =>
    rw [additions]
    by_cases h : x ∈ t
    · rw [ite_eq_left h, ih]
    · rw [ite_eq_right h, fresh, ite_eq_right h, ih]

/-- Every inserted node receives its consecutive ordinal. -/
theorem numbered (t suffix : List α) (valid : fresh t suffix = true) :
    suffix.map (fun x => ordinal x (t ++ suffix)) = List.range' t.length suffix.length := by
  induction suffix generalizing t with
  | nil => rfl
  | cons x xs ih =>
    rw [fresh] at valid
    split at valid
    · cases valid
    · next h =>
      rw [List.map_cons, freshOrdinal x t xs h, List.length_cons, List.range'_succ]
      have eq := ih (t ++ [x]) valid
      rw [extend, nextSize] at eq
      rw [eq]

/-- Interspersed repeated binds have the same answers in the final table. -/
theorem bindings (t trace : List α) :
    run t trace = (t ++ additions t trace,
      trace.map (fun x => ordinal x (t ++ additions t trace))) := by
  induction trace generalizing t with
  | nil => rw [run, additions, atEnd]; rfl
  | cons x xs ih =>
    rw [run, additions, List.map_cons]
    by_cases h : x ∈ t
    · rw [ite_eq_left h, ite_eq_left h, ih, stable x t _ h]
    · rw [ite_eq_right h, ite_eq_right h, ih, extend, freshOrdinal x t _ h]

def commit (current expected suffix : List α) : Bool × List α :=
  if current = expected ∧ fresh current suffix = true then
    (true, current ++ suffix)
  else (false, current)

theorem rejected (current expected suffix : List α)
    (failed : (commit current expected suffix).1 = false) :
    (commit current expected suffix).2 = current := by
  rw [commit] at failed ⊢
  split
  · next h => rw [ite_eq_left h] at failed; cases failed
  · rfl

theorem replay (current expected trace suffix : List α)
    (same : current = expected) (saved : suffix = additions expected trace) :
    commit current expected suffix = (true, (run current trace).1) ∧
    (run current trace).2 = trace.map (fun x => ordinal x (commit current expected suffix).2) := by
  subst expected
  subst suffix
  rw [commit, ite_eq_left ⟨rfl, recorded current trace⟩, bindings]
  exact ⟨rfl, rfl⟩

#print axioms stable
#print axioms recorded
#print axioms numbered
#print axioms bindings
#print axioms rejected
#print axioms replay

end Yuami.Binders
