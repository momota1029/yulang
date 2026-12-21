import Yulang.ArrowPackets

/-!
Ordinary strict source calls and primitive operations evaluate two
operands in the same lexical environment. A return frame retains the
first operand while evaluating the second.
-/
namespace Yulang.SourceCalls
open UnifiedInference.ArrowPackets

variable {Name A : Type} [DecidableEq Name]

def slot (x : Name) : List (Option Name) → Option Nat
  | [] => none
  | y :: ys => if y = some x then some 0 else (slot x ys).map Nat.succ

def lookup (x : Name) : List (Option Name × A) → Option A
  | [] => none
  | (y,v) :: xs => if y = some x then some v else lookup x xs

theorem resolve_eq (x : Name) (env : List (Option Name × A)) :
    (slot x (env.map Prod.fst)).bind (fun i => (env.map Prod.snd)[i]?) = lookup x env := by
  induction env with
  | nil => rfl
  | cons b xs ih =>
    obtain ⟨y,v⟩ := b
    by_cases h : y = some x
    · simp [slot, lookup, h]
    · simp [slot, lookup, h, ← ih]
      cases slot x (xs.map Prod.fst) <;> simp

theorem temporary (x : Name) (env : List (Option Name)) :
    slot x (none :: env) = (slot x env).map Nat.succ := by simp [slot]

theorem arm (p k x : Name) (env : List (Option Name)) :
    slot x (some p :: some k :: env) =
      if p = x then some 0 else if k = x then some 1 else (slot x env).map (· + 2) := by
  by_cases a : p = x <;> by_cases b : k = x <;> simp [slot, a, b, Function.comp_def]

variable {n : Nat} {Key Atom : Type}

-- Use the kernel pair protocol for the evaluation order. Defunctionalize
-- the consumer in the return frame instead of allocating a pair.
variable (M : Machine n Key Atom)

theorem function_first (fn arg : Term n Key Atom) (env : List (Job n Key Atom)) :
    enter env (.pair fn arg) =
      .chain (.eval fn env) (.left (.eval arg env)) := rfl

theorem argument_next (arg : Job n Key Atom) (fn : Object n Key Atom) :
    accept M (.left arg) fn = .chain arg (.right fn) := rfl

def consume (op : Object n Key Atom → Object n Key Atom → Job n Key Atom) :
    Job n Key Atom → Job n Key Atom
  | .value (.pair x y) => op x y
  | _ => .stuck

theorem finish_eq (op : Object n Key Atom → Object n Key Atom → Job n Key Atom)
    (x y : Object n Key Atom) :
    consume op (accept M (.right x) y) = op x y := rfl

theorem strict_call (fn arg : Object n Key Atom) :
    consume (fun x y => call M x (.value y)) (accept M (.right fn) arg) =
      accept M (.apply (.value arg)) fn := rfl

-- Candidate handlers arrive in decreasing stack position. A callback
-- shield at 'upper' hides handlers below it only upon encountering the
-- matching activation. All candidates already visited are above that
-- activation. One saved head therefore suffices to filter this interval.
def discharge (upper : Nat) (best : Option Nat) : Option Nat :=
  best.filter (fun i => upper ≤ i)

theorem discharge_eq (upper : Nat) (seen : List Nat)
    (h : seen.Pairwise (· > ·)) :
    discharge upper seen.head? = (seen.filter (fun i => upper ≤ i)).head? := by
  cases seen with
  | nil => rfl
  | cons i is =>
    by_cases hi : upper ≤ i
    · simp [discharge, hi]
    · have tail : is.filter (fun j => decide (upper ≤ j)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro j hj
        have lt : i > j := (List.pairwise_cons.mp h).1 j hj
        simp
        omega
      simp [discharge, hi, tail] <;> omega

-- A shield carried by an escaped value has no effect in the absence
-- of its corresponding activation.
theorem absent_eq (seen : List Nat) : discharge 0 seen.head? = seen.head? := by
  cases seen <;> simp [discharge]

end Yulang.SourceCalls
