import Yulang.KnownCalls

/-!
Dispatch after both strict operands return. A site's table contains only
code, never a branch decision, a dynamic argument, or a saved continuation.
The premise on admitted entries is local to each actual pair of values.
-/
namespace Yulang.SelectedCalls
open Yulang.KnownCalls

inductive Value where
  | closure (body : Nat)
  | scalar (n : Nat)
  | crossed
  | resume

def identify : Value → Value → Option (Key × Nat)
  | .closure f, .closure g => some ((f, some g), 0)
  | .closure f, .scalar n => some ((f, none), n)
  | _, _ => none

abbrev Table := List (Key × Code)

def lookup (key : Key) : Table → Option Code
  | [] => none
  | (k,c) :: rest => if k = key then some c else lookup key rest

theorem lookup_mem (key : Key) (rows : Table) (c : Code)
    (hit : lookup key rows = some c) : (key,c) ∈ rows := by
  induction rows with
  | nil => contradiction
  | cons row rows ih =>
    obtain ⟨k,d⟩ := row
    by_cases h : k = key
    · simp [lookup,h] at hit
      simp [h,hit]
    · exact List.mem_cons_of_mem _ (ih (by simpa [lookup,h] using hit))

variable {R : Type}
variable (fallback : Value → Value → R) (finish : Option Nat → R)
variable (next : Dispatch) (bodies : Nat → Expr)

def invoke (rows : Table) (f x : Value) : R :=
  match identify f x with
  | none => fallback f x
  | some (key, n) =>
    match lookup key rows with
    | none => fallback f x
    | some c => finish (run next n c)

-- The compiler must establish a pure scalar body with the specified
-- identity and no additional environment dependencies for each entry.
def Valid (rows : Table) : Prop :=
  ∀ key c, (key,c) ∈ rows → c = lower key.2 (bodies key.1) ∧
    ∀ f x n, identify f x = some (key,n) →
      fallback f x = finish (eval next key.2 n (bodies key.1))

theorem invoke_eq (rows : Table) (valid : Valid fallback finish next bodies rows)
    (f x : Value) : invoke fallback finish next rows f x = fallback f x := by
  unfold invoke
  cases e : identify f x with
  | none => rfl
  | some v =>
    obtain ⟨key,n⟩ := v
    cases h : lookup key rows with
    | none => simp [h]
    | some c =>
      obtain ⟨code, spec⟩ := valid key c (lookup_mem key rows c h)
      simp [h, code, lower_eq, spec f x n e]

-- The continuation may produce different operands on every resumption.
-- This statement concerns dispatch after selection, not capture itself.
theorem replay_eq {A : Type} (rows : Table) (valid : Valid fallback finish next bodies rows)
    (resume : A → Value × Value) (answers : List A) :
    answers.map (fun a => invoke fallback finish next rows (resume a).1 (resume a).2) =
    answers.map (fun a => fallback (resume a).1 (resume a).2) := by
  simp only [invoke_eq fallback finish next bodies rows valid]

end Yulang.SelectedCalls
