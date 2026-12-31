import Std

/-!
# Compiling local declaration headers

A block interleaves unannotated immutable initializers with arbitrary
statements. Opening a header is pure, evaluating its RHS need not be.
A successful initialization updates the restriction and storage state
even for a discarded name or for a right hand side of bottom type.
-/
namespace Yulang.UnifiedInference.LocalBlock

variable {S N E A V : Type}

inductive Command (S N : Type) where
  | openHeader (site : S)
  | named (site : S) (name : Option N)
  | other (site : S)

structure Rules (S N E A V : Type) where
  /-- The general header reader may depend on the scope. -/
  header : S → A → Except E (Option N)
  rhs : S → A → Except E (A × V)
  restrict : S → A → V → A × V
  store : S → A → V → A
  bind : N → A → V → A
  other : S → A → Except E A

variable (r : Rules S N E A V)

def initialValue (s : S) (n : Option N) (a : A) : Except E A :=
  match r.rhs s a with
  | .error e => .error e
  | .ok (b, v) =>
    let (c, w) := r.restrict s b v
    let d := r.store s c w
    .ok (match n with | none => d | some k => r.bind k d w)

def step : Command S N → A → Except E A
  | .other s, a => r.other s a
  | .named s n, a => initialValue r s n a
  | .openHeader s, a =>
    match r.header s a with
    | .error e => .error e
    | .ok n => initialValue r s n a

def run : List (Command S N) → A → Except E A
  | [], a => .ok a
  | c :: cs, a =>
    match step r c a with
    | .error e => .error e
    | .ok b => run cs b

variable (name : S → Option (Option N))

def prepare : Command S N → Command S N
  | .openHeader s => match name s with
    | some n => .named s n
    | none => .openHeader s
  | c => c

def Exact : Prop :=
  ∀ s n, name s = some n → ∀ a, r.header s a = .ok n

theorem one (h : Exact r name) (c : Command S N) (a : A) :
    step r (prepare name c) a = step r c a := by
  cases c with
  | openHeader s =>
    cases e : name s with
    | some n => simp [prepare, step, e, h s n e a]
    | none => simp [prepare, e]
  | _ => rfl

/-- In particular no header has to be forced beyond the failing step.
Each invocation may start from a different lexical and solver state. -/
theorem block (h : Exact r name) (cs : List (Command S N)) (a : A) :
    run r (cs.map (prepare name)) a = run r cs a := by
  induction cs generalizing a with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons, run, one r name h, run]
    cases step r c a with
    | error => rfl
    | ok b => exact ih b

theorem discarded (s : S) (a b : A) (v : V) (hr : r.rhs s a = .ok (b, v)) :
    initialValue r s none a = .ok (r.store s (r.restrict s b v).1 (r.restrict s b v).2) := by
  simp [initialValue, hr]

end Yulang.UnifiedInference.LocalBlock
