import Fresh.ScriptAlternatives

/-! §§3.3, 5.5. A positional spine is applied one argument at a time.
    In particular the value returned by the previous application can
    select a different handler on every resumption. -/
namespace Fresh.Effect.ScriptRows.Application
open StateRows
variable {n : Nat} {A B V : Type}

abbrev Step (n : Nat) (A : Type) := A → Trace n A → Trace n A

def applyAll (step : Step n A) (callee : Trace n A) (args : List (Trace n A)) :=
  args.foldl (fun f arg => f.bind fun v => step v arg) callee

def curried (step : Step n A) (v : A) : List (Trace n A) → Trace n A
  | [] => .ret v
  | a :: rest => (step v a).bind fun u => curried step u rest

/-- Equality of whole request trees, including a selector which performs
    an operation, never returns, or is resumed more than once. -/
theorem order (step : Step n A) (callee : Trace n A) (args : List (Trace n A)) :
    applyAll step callee args = callee.bind fun v => curried step v args := by
  induction args generalizing callee with
  | nil => exact (Trace.bind_ret callee).symm
  | cons a rest ih =>
    change applyAll step (callee.bind fun v => step v a) rest = _
    rw [ih,Trace.assoc]
    rfl

inductive Target (n : Nat) (A B V : Type) where
  | strict (f : A → Trace n B)
  | handler {w : Nat} (p : Program w V A B) (r : Report)
      (base : Nat) (cells : ScriptHandler.Cells V)

def Target.call (t : Trace n A) : Target n A B V → Trace n B
  | .strict f => t.bind f
  | .handler p r base cells => p.execute r base cells t

def Target.valid (input output : Row n) : Target n A B V → Prop
  | .strict f => (∀ x, input x → output x) ∧ ∀ a, safe output (f a)
  | .handler p r _ _ => r.check = true ∧ p.Valid r ∧
      ∀ x, r.projected input x → output x

theorem selected {input output : Row n} {t : Trace n A} (ht : safe input t)
    (u : Target n A B V) (h : u.valid input output) : safe output (u.call t) := by
  cases u with
  | strict f =>
    exact sequence (Trace.Fits.mono ht h.1 (fun _ => id)) h.2
  | handler p r base cells =>
    have run := p.execution r h.1 h.2.1 input base cells t ht
    rw [r.exact h.1] at run
    exact Trace.Fits.mono run h.2.2 (fun _ => id)

theorem dispatch {input output prefixRow : Row n} {t : Trace n A}
    (f : Trace n (Target n A B V)) (hf : f.Fits prefixRow (Target.valid input output))
    (ht : safe input t) :
    safe (join output prefixRow) (f.bind (Target.call t)) :=
  hf.bind fun u hu => selected ht u hu

/-- A strict alternative forces the entire input row, even if every
    other possible target handles it completely. -/
theorem strict_necessary (input output : Row n) (f : Nat → Trace n B)
    (all : ∀ t : Trace n Nat, safe input t → safe output ((Target.strict (V := Nat) f).call t)) :
    ∀ x, input x → output x :=
  fun x hx => (all (.ask x 0 .ret) ⟨hx,fun _ => True.intro⟩).1

end Fresh.Effect.ScriptRows.Application
