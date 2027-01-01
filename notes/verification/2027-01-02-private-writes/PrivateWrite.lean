/-! The state includes the observer and choice log. An initializer may
fail, or use an ordinary fallback, without taking the prepared path. -/
namespace PrivateWrite

inductive Event where
  | localValue
  | other

inductive Action (S V R : Type) where
  | stop (result : R)
  | proceed (next : S)
  | store (index : Nat) (value : V) (prepared : Bool)

variable {S V R I : Type}
variable (step : I → S → Action S V R) (emit : Nat → V → S → Option S)
  (write : Nat → V → S → Option S) (fail : S → R) (finish : S → R)

-- Only a successful fast read reaches store with prepared=true.
def run (observe : Bool) : List I → S → R
  | [], s => finish s
  | x :: xs, s =>
    match step x s with
    | .stop r => r
    | .proceed t => run observe xs t
    | .store i v fast =>
      match if fast && !observe then some s else emit i v s with
      | none => fail s
      | some t =>
        match write i v t with
        | none => fail t
        | some u => run observe xs u

/-- For any entry suffix. An ordinary instruction may emit, reject, or
change the observer before the next private instruction is executed. -/
theorem omit_exact (event : Nat → Event)
    (checked : ∀ x s i v, step x s = .store i v true → event i = .localValue)
    (silent : ∀ i v s, event i = .localValue → emit i v s = some s)
    (xs : List I) (s : S) :
    run step emit write fail finish false xs s = run step emit write fail finish true xs s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [run, run]
    cases h : step x s with
    | stop => rfl
    | proceed => apply ih
    | store i v fast =>
      have same : (if fast && !false then some s else emit i v s) = emit i v s := by
        cases fast with
        | false => rfl
        | true => exact (silent i v s (checked x s i v h)).symm
      simp only [same, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false, ih]

#print axioms omit_exact
end PrivateWrite
