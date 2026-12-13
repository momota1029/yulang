import Std

namespace Fresh.ScriptSurface

/-! §§3.9, 3c.7. The application tree is resolved before this step.
    A hole is the do marker in one RHS. Its implementation uses a
    reference to the closure of the remaining block. The argument
    domain may itself consist of computations. -/
inductive Term (A : Type)
  | atom (a : A)
  | hole
  | call (f arg : Term A)
  | pipe (arg f : Term A)

inductive Core (A : Type)
  | atom (a : A)
  | continuation
  | call (f arg : Core A)

variable {A V : Type}

def lower : Term A → Core A
  | .atom a => .atom a
  | .hole => .continuation
  | .call f a | .pipe a f => .call (lower f) (lower a)

def source (read : A → V) (apply : V → V → V) (k : V) : Term A → V
  | .atom a => read a
  | .hole => k
  | .call f arg => apply (source read apply k f) (source read apply k arg)
  | .pipe x f => apply (source read apply k f) (source read apply k x)

def target (read : A → V) (apply : V → V → V) (k : V) : Core A → V
  | .atom a => read a
  | .continuation => k
  | .call f arg => apply (target read apply k f) (target read apply k arg)

theorem application (read : A → V) (apply : V → V → V) (k) (x) :
    target read apply k (lower x) = source read apply k x := by
  induction x <;> simp_all [target, lower, source]

def Term.nodes : Term A → Nat
  | .atom _ | .hole => 1
  | .call f a | .pipe f a => f.nodes + a.nodes + 1

def Core.nodes : Core A → Nat
  | .atom _ | .continuation => 1
  | .call f a => f.nodes + a.nodes + 1

theorem nodes (x : Term A) : (lower x).nodes = x.nodes := by
  induction x <;> simp_all [lower, Term.nodes, Core.nodes, Nat.add_comm]

/-- §3c.1. Integer endpoints are unbounded. Test against the last
    included integer, even for an empty interval. -/
theorem half_open (i last : Int) : (i > last - 1) ↔ ¬ i < last :=
  Int.sub_one_lt_iff.trans Int.not_lt.symm

theorem visits (start last : Int) (offset : Nat) :
    ¬ start + offset > last - 1 ↔ offset < (last - start).toNat := by
  have h : ∀ (n : Int), offset < n.toNat ↔ (offset : Int) < n := by
    intro n
    cases n with
    | ofNat k => exact Int.ofNat_lt.symm
    | negSucc k =>
      have ge := Int.le_trans (Int.le_of_lt (Int.negSucc_lt_zero k)) (Int.natCast_nonneg offset)
      exact iff_of_false (Nat.not_lt_zero _) (Int.not_lt_of_ge ge)
  change (¬ last - 1 < start + offset) ↔ _
  rw [Int.sub_one_lt_iff, Int.not_le, h, ← Int.add_lt_add_iff_left start (b := ↑offset),
    Int.add_comm start (last - start), Int.sub_add_cancel]

/-! §3c.6. A reference denotes the identity of a location. Branching
    on a reference selects an identity, not a snapshot of its value.
    The compiler can dispatch on a finite list of possible locations. -/
abbrev Store (V : Type) := Nat → V

def put (s : Store V) (k : Nat) (v : V) : Store V :=
  fun j => if j = k then v else s j

def dispatch (s : Store V) (k : Nat) (v : V) : List Nat → Option (Store V)
  | [] => none
  | j::js => if k = j then some (put s j v) else dispatch s k v js

theorem assigned (s : Store V) (k : Nat) (v : V) (xs) :
    dispatch s k v xs = if k ∈ xs then some (put s k v) else none := by
  induction xs with
  | nil => simp [dispatch]
  | cons j js ih =>
    by_cases eq : k = j <;> simp [dispatch, eq, ih]

theorem selected (s : Store V) (left right : List Nat) (b : Bool) (i j : Nat)
    (a : i ∈ left) (c : j ∈ right) (v : V) (x : Nat) :
    (dispatch s (if b then i else j) v (left ++ right)).map (fun t => t x) =
      some (if x = (if b then i else j) then v else s x) := by
  cases b <;> simp [assigned, put, a, c]

end Fresh.ScriptSurface
