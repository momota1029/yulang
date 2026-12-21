import Yulang.DirectCalls

/-!
A scalar fragment after the direct-call gate. Names denote resolved, closed
bodies. A function argument can only be a name or the current parameter.
Specialization changes the dispatch key and removes function arguments
from the residual code. Scalar arguments are still evaluated strictly.
-/
namespace Yulang.KnownCalls

inductive Ref where
  | name (id : Nat)
  | formal

def resolve (cb : Option Nat) : Ref → Option Nat
  | .name id => some id
  | .formal => cb

inductive Expr where
  | lit (n : Nat)
  | param
  | bin (op : Nat → Nat → Nat) (x y : Expr)
  | branch (test yes no : Expr)
  | call (fn : Ref) (arg : Expr)
  | pass (fn actual : Ref)

abbrev Key := Nat × Option Nat
abbrev Dispatch := Key → Nat → Option Nat

-- A key identifies a single body version. Only the scalar register
-- varies between invocations of the same version.
inductive Code where
  | lit (n : Nat)
  | param
  | bin (op : Nat → Nat → Nat) (x y : Code)
  | branch (test yes no : Code)
  | call (id : Nat) (arg : Code)
  | enter (key : Key)
  | invalid

def lower (cb : Option Nat) : Expr → Code
  | .lit n => .lit n
  | .param => .param
  | .bin op x y => .bin op (lower cb x) (lower cb y)
  | .branch c x y => .branch (lower cb c) (lower cb x) (lower cb y)
  | .call f a =>
    match resolve cb f with
    | some id => .call id (lower cb a)
    | none => .invalid
  | .pass f g =>
    match resolve cb f, resolve cb g with
    | some id, some k => .enter (id, some k)
    | _, _ => .invalid

def eval (next : Dispatch) (cb : Option Nat) (arg : Nat) : Expr → Option Nat
  | .lit n => some n
  | .param => some arg
  | .bin op x y => do
    let a ← eval next cb arg x
    let b ← eval next cb arg y
    pure (op a b)
  | .branch c x y => do
    let a ← eval next cb arg c
    if a = 0 then eval next cb arg y else eval next cb arg x
  | .call f a => do
    let id ← resolve cb f
    let v ← eval next cb arg a
    next (id, none) v
  | .pass f g => do
    let id ← resolve cb f
    let k ← resolve cb g
    next (id, some k) 0

def run (next : Dispatch) (arg : Nat) : Code → Option Nat
  | .lit n => some n
  | .param => some arg
  | .bin op x y => do
    let a ← run next arg x
    let b ← run next arg y
    pure (op a b)
  | .branch c x y => do
    let a ← run next arg c
    if a = 0 then run next arg y else run next arg x
  | .call id a => do
    let v ← run next arg a
    next (id, none) v
  | .enter key => next key 0
  | .invalid => none

theorem lower_eq (next : Dispatch) (cb : Option Nat) (arg : Nat) (e : Expr) :
    run next arg (lower cb e) = eval next cb arg e := by
  induction e with
  | call f a ih => cases h : resolve cb f <;> simp [lower, run, eval, h, ih]
  | pass f g =>
    cases h : resolve cb f <;> cases k : resolve cb g <;> simp [lower, run, eval, h, k]
  | _ => simp_all [lower, run, eval]

def source (bodies : Nat → Expr) : Nat → Dispatch
  | 0 => fun _ _ => none
  | n+1 => fun (id, cb) a => eval (source bodies n) cb a (bodies id)

def machine (table : Key → Code) : Nat → Dispatch
  | 0 => fun _ _ => none
  | n+1 => fun key a => run (machine table n) a (table key)

theorem specialize_eq (bodies : Nat → Expr) (depth : Nat) :
    machine (fun (id, cb) => lower cb (bodies id)) depth = source bodies depth := by
  induction depth with
  | zero => rfl
  | succ n ih =>
    funext key a
    obtain ⟨id, cb⟩ := key
    simp [machine, source, ih, lower_eq]

-- A finite table can decline any key. The ordinary entry still sees
-- the current callback and scalar argument, including at nested calls.
def mixed (bodies : Nat → Expr) (table : Key → Option Code) : Nat → Dispatch
  | 0 => fun _ _ => none
  | n+1 => fun key a =>
    match table key with
    | some code => run (mixed bodies table n) a code
    | none => eval (mixed bodies table n) key.2 a (bodies key.1)

theorem mixed_eq (bodies : Nat → Expr) (table : Key → Option Code)
    (valid : ∀ key code, table key = some code → code = lower key.2 (bodies key.1))
    (depth : Nat) : mixed bodies table depth = source bodies depth := by
  induction depth with
  | zero => rfl
  | succ n ih =>
    funext key a
    obtain ⟨id, cb⟩ := key
    cases h : table (id, cb) with
    | none => simp [mixed, source, h, ih]
    | some c => simp [mixed, source, h, ih, valid _ _ h, lower_eq]

end Yulang.KnownCalls
