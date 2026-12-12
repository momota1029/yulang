import Fresh.EffectTwiceRank
import Fresh.EffectEndo

/-! A separate layer of requests carrying actual closures. A closure
    may perform the underlying first-order effects. Its continuation
    takes a function too, so no number or type tag encodes a callback. -/
namespace Fresh.Effect.Twice
variable {n : Nat} {α : Type}

abbrev Fn (n : Nat) := Nat → Trace n Nat

def power (f : Fn n) : Nat → Fn n
  | 0 => .ret
  | m+1 => fun x => (power f m x).bind f

theorem two (f : Fn n) (x) : power f 2 x = (f x).bind f := rfl

theorem power_safe {P : Nat → Prop} {row : Row n} {f : Fn n}
    (ok : ∀ x, P x → (f x).Fits row P) (m x) (h : P x) :
    (power f m x).Fits row P := by
  induction m with
  | zero => exact h
  | succ m ih => exact ih.same ok

/-- Transporting the composed function never resets its hidden origins. -/
theorem power_carry (p q : Zone n) (f : Fn n) (m) :
    carry p q EndoShape (power f m) = power (carry p q EndoShape f) m := by
  funext x
  induction m with
  | zero => rfl
  | succ m ih =>
    change ((power f m x).bind f).map p q id = _
    rw [Trace.map_bind p q id id _ f (carry p q EndoShape f) (fun _ => rfl)]
    change (power f m x).map p q id = _ at ih
    rw [ih]
    rfl

inductive Events (n : Nat) (α : Type) (h : Nat := n) where
  | ret (x : α)
  | ask (o : Mark n) (x : Nat) (resume : Nat → Events n α h)
  | invoke (o : Mark h) (f : Fn n) (resume : Fn n → Events n α h)

namespace Events

def lift {h : Nat} : Trace n α → Events n α h
  | .ret x => .ret x
  | .ask o x k => .ask o x fun y => lift (k y)

/-- Evaluate the function expression once, then suspend at the request.
    Applying the returned closure is entirely up to the continuation. -/
def send (o : Mark n) (resume : Fn n → Trace n α) : Trace n (Fn n) → Events n α
  | .ret f => .invoke o f (fun g => lift (resume g))
  | .ask m x k => .ask m x fun y => send o resume (k y)

/-- A single shallow operation arm. On a miss both the function and
    the original marker are forwarded to the enclosing handler. -/
def handle {h} (target : Mark h) (m : Nat) : Events n α h → Events n α h
  | .ret x => .ret x
  | .ask o x k => .ask o x fun y => handle target m (k y)
  | .invoke o f k =>
    if o = target then k (power f m)
    else .invoke o f fun g => handle target m (k g)

theorem miss {o target : Mark n} (ne : o ≠ target) (f : Fn n) (k : Fn n → Events n α) (m) :
    handle target m (.invoke o f k) = .invoke o f (fun g => handle target m (k g)) := by
  rw [handle,ite_eq_right ne]

theorem protected_call (p : Zone n) (site : Fin n) (mask : Permission) (key : Key)
    (no : mask.allows key = false) (f : Fn n) (k : Fn n → Events n α) (m) :
    let hidden := move p (enter p site mask) (raw key)
    handle (raw key) m (.invoke hidden f k) =
      .invoke hidden f (fun g => handle (raw key) m (k g)) :=
  miss (denied p (raw key) site mask no rfl key) _ _ _

theorem handled (target : Mark n) (m : Nat) (make : Trace n (Fn n))
    (resume : Fn n → Trace n α) :
    handle target m (send target resume make) =
      lift (make.bind fun f => resume (power f m)) := by
  induction make with
  | ret => simp only [send,handle,ite_true,Trace.bind]
  | ask _ _ _ ih => simp only [send,handle,Trace.bind,lift,ih]

theorem twice (target : Mark n) (f : Fn n) (x) :
    handle target 2 (send target (fun g => g x) (.ret f)) =
      lift ((f x).bind f) := by rw [handled]; rfl

end Events
end Fresh.Effect.Twice
