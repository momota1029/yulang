import Yulang.OrderedTree

/-!
# Private continuations for recursive case analysis

A case may return an accumulator, tail-call another case or save a frame
before descending. A frame packages the return site and live operands.
Resuming it can inspect the returned value to choose the next action.

The input, frames and accumulator are immutable values. A checked step
may decline but cannot perform an observable effect. Correct decoding
of cases, capture of live operands and these purity checks are premises.
Fuel counts dispatches in this model, independently of VM call depth.
-/
namespace Yulang.RecursiveFrames

inductive Site (T F : Type) where
  | enter (tree : T)
  | resume (frame : F)

inductive Action (T F S : Type) where
  | done (result : S)
  | tail (child : T) (arg : S)
  | call (child : T) (arg : S) (frame : F)

abbrev Code (T F S : Type) := Site T F → S → Option (Action T F S)

variable {T F S : Type}

/-- Recursive evaluation, indexed by the number of case and return sites
executed. The continuation of a call receives the child's actual result. -/
inductive Eval (code : Code T F S) : Site T F → S → S → Nat → Prop where
  | done (h : code q x = some (.done y)) : Eval code q x y 1
  | tail (h : code q x = some (.tail t a))
      (sub : Eval code (.enter t) a y n) : Eval code q x y (n + 1)
  | call (h : code q x = some (.call t a f))
      (sub : Eval code (.enter t) a b n)
      (next : Eval code (.resume f) b y m) : Eval code q x y (n + m + 1)

/-- Only returning through the empty stack publishes an answer. -/
def run (code : Code T F S) : Nat → Site T F → S → List F → Option S
  | 0, _, _, _ => none
  | fuel + 1, q, x, stack =>
    match code q x with
    | none => none
    | some (.done y) =>
      match stack with
      | [] => some y
      | f :: rest => run code fuel (.resume f) y rest
    | some (.tail t a) => run code fuel (.enter t) a stack
    | some (.call t a f) => run code fuel (.enter t) a (f :: stack)

def unwind (code : Code T F S) (fuel : Nat) (y : S) : List F → Option S
  | [] => some y
  | f :: rest => run code fuel (.resume f) y rest

variable {code fast : Code T F S} {q : Site T F} {x y : S} {n : Nat}

/-- A complete recursive evaluation consumes exactly its own dispatches
before handing its result to the pending continuation. -/
theorem stack (ev : Eval code q x y n) (extra : Nat) (pending : List F) :
    run code (n + extra) q x pending = unwind code extra y pending := by
  induction ev generalizing extra pending with
  | done h => cases pending <;> simp [Nat.succ_add, run, h, unwind]
  | tail h _ ih => simp [Nat.succ_add, run, h, ih]
  | call h _ _ sub next =>
    rw [Nat.succ_add, run, h, Nat.add_assoc]
    exact (sub _ _).trans (next _ _)

/-- Successful checks must agree on the entire action, including the
saved frame. Nothing is required of a declined step. -/
def Refines (fast code : Code T F S) : Prop :=
  ∀ q x action, fast q x = some action → code q x = some action

theorem replay (ok : Refines fast code) (fuel extra : Nat) (pending : List F)
    (success : run fast fuel q x pending = some y) :
    run code (fuel + extra) q x pending = some y := by
  induction fuel generalizing q x pending with
  | zero => simp [run] at success
  | succ fuel ih =>
    rw [run] at success
    rw [Nat.succ_add, run]
    cases h : fast q x with
    | none => simp [h] at success
    | some a =>
      rw [h] at success
      rw [ok _ _ _ h]
      cases a with
      | done z =>
        cases pending with
        | nil => exact success
        | cons _ _ => exact ih _ success
      | tail _ _ => exact ih _ success
      | call _ _ _ => exact ih _ success

def dispatch (fast : Code T F S) (fuel : Nat) (original : T → S → S) (t : T) (s : S) : S :=
  match run fast fuel (.enter t) s [] with
  | some y => y
  | none => original t s

/-- Even a late rejection restarts at the initial tree and accumulator.
It suffices to have a source derivation for this input. -/
theorem dispatch_exact (ok : Refines fast code) (fuel : Nat) (original : T → S → S)
    (t : T) (s : S) (ev : Eval code (.enter t) s (original t s) n) :
    dispatch fast fuel original t s = original t s := by
  unfold dispatch
  cases h : run fast fuel (.enter t) s [] with
  | none => rfl
  | some v =>
    have e := replay ok fuel n [] h
    rw [Nat.add_comm, stack ev, unwind] at e
    exact (Option.some.inj e).symm

namespace InOrder
open OrderedTree

variable {K V : Type}

abbrev Frame (K V : Type) := (K × V) × Tree K V

/-- The frame holds the entry and untouched right subtree while the
left subtree runs. After the callback, the right call is in tail position. -/
def visit (step : S → K × V → Option S) : Code (Tree K V) (Frame K V) S
  | .enter .empty, s => some (.done s)
  | .enter (.node l k v r), s => some (.call l s ((k, v), r))
  | .resume (kv, r), s => (step s kv).map (.tail r ·)

def full (step : S → K × V → S) := visit (fun s kv => some (step s kv))

/-- A binary tree with n entries has n+1 empty children, n descents
and n callback sites. No ordering or balance premise is needed. -/
theorem derive (step : S → K × V → S) (t : Tree K V) (s : S) :
    Eval (full step) (.enter t) s (fold step t s) (3 * Update.count t + 1) := by
  induction t generalizing s with
  | empty => exact .done rfl
  | node l k v r ihl ihr =>
    rw [Update.count, show 3 * (1 + Update.count l + Update.count r) + 1 =
      (3 * Update.count l + 1) + ((3 * Update.count r + 1) + 1) + 1 by omega]
    exact .call rfl (ihl s) (.tail rfl (ihr _))

theorem run_order (step : S → K × V → S) (t : Tree K V) (s : S) (extra : Nat) :
    run (full step) (3 * Update.count t + 1 + extra) (.enter t) s [] =
      some ((entries t).foldl step s) := by
  rw [stack (derive step t s), unwind, traversal]

/-- The callback may depend on the accumulator and need not commute.
In particular, the accumulator can record the sequence of visited entries. -/
theorem order (step : S → K × V → S) (check : S → K × V → Option S)
    (correct : ∀ s kv y, check s kv = some y → step s kv = y)
    (fuel : Nat) (t : Tree K V) (s : S) :
    dispatch (visit check) fuel (fold step) t s = (entries t).foldl step s := by
  have ok : Refines (visit check) (full step) := by
    rintro (t | ⟨kv, r⟩) z action h
    · cases t <;> exact h
    · cases e : check z kv with
      | none => simp [visit, e] at h
      | some y => simpa [full, visit, e, correct _ _ _ e] using h
  exact (dispatch_exact ok fuel (fold step) t s (derive step t s)).trans (traversal step t s)

end InOrder
end Yulang.RecursiveFrames
