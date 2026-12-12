import Fresh.EffectFromNamed

/-! A pure call can return a value or a closure. The closure stores
    exactly the evaluation environment at the point of suspension.
    Resuming it never re-enters the record pattern. -/
namespace Fresh.Effect.Branch.Regular.Nested.Args.Source

inductive Returned where
  | scalar (value : Value)
  | closure (env : Store) (next : Nat) (rest : List Nat) (body : Term)

namespace Returned

def value? : Returned → Option Value
  | .scalar v => some v
  | .closure .. => none

def arity : Returned → Nat
  | .scalar _ => 0
  | .closure _ _ xs _ => xs.length + 1

def supply (body : Term) (env : Store) : List Nat → List Value → Option Returned
  | [], [] => (body.run env).map scalar
  | x :: xs, [] => some (.closure env x xs body)
  | x :: xs, v :: vs => supply body (set env x v) xs vs
  | [], _ :: _ => none

def apply (v : Value) : Returned → Option Returned
  | .scalar _ => none
  | .closure env x xs body => supply body (set env x v) xs []

theorem supply_append (body env xs vs ws) :
    supply body env xs (vs ++ ws) =
      (supply body env xs vs).bind fun r => ws.foldlM (fun f v => f.apply v) r := by
  induction vs generalizing env xs with
  | nil =>
    induction ws generalizing env xs with
    | nil =>
      rw [List.nil_append]
      cases supply body env xs [] <;> rfl
    | cons v ws ih =>
      cases xs with
      | nil => simp only [supply]; cases body.run env <;> rfl
      | cons x xs => exact ih (set env x v) xs
  | cons v vs ih =>
    cases xs with
    | nil => rfl
    | cons x xs => exact ih (set env x v) xs

def capture (xs : List Nat) (body : Term) (r : Store) (vs : List Value) (env : Store) :
    List Decl → Option Returned
  | [] => supply body env xs vs
  | p :: ps => (select env r p).bind fun v => capture xs body r vs (set env p.name v) ps

theorem supply_value (body env xs vs) :
    (supply body env xs vs).bind value? = (bindArgs env xs vs).bind (Term.run · body) := by
  induction xs generalizing env vs with
  | nil =>
    cases vs with
    | nil => simp only [supply,bindArgs,Option.bind_some]; cases body.run env <;> rfl
    | cons => rfl
  | cons x xs ih =>
    cases vs with
    | nil => rfl
    | cons v vs => exact ih (set env x v) vs

theorem capture_value (xs body r vs env ps) :
    (capture xs body r vs env ps).bind value? = applyFn xs body r vs env ps := by
  induction ps generalizing env with
  | nil => exact supply_value ..
  | cons p ps ih =>
    simp only [capture,applyFn]
    cases select env r p with
    | none => rfl
    | some v => exact ih (set env p.name v)

end Returned

def Program.startAt (p : Program) (env : Store) : Option Returned := do
  let (r,vs) ← p.args.run env
  Returned.capture p.positional p.body r vs env p.params

abbrev Program.start (p : Program) := p.startAt empty

theorem Program.start_value (p : Program) (env : Store) :
    (p.startAt env).bind Returned.value? = p.runAt env := by
  rw [startAt,runAt]
  cases p.args.run env with
  | none => rfl
  | some pair => exact Returned.capture_value ..

end Fresh.Effect.Branch.Regular.Nested.Args.Source
