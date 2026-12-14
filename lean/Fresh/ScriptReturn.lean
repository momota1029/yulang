import Fresh.ScriptHandlerState
import Fresh.ScriptDispatch

/-! §5.3. A tail reinstallation forwards a closure unchanged. Its arm
    never selects from the incomplete table of normal-return tags. -/
namespace Fresh.ScriptEscape.Direct
open Effect ScriptHandlerState ScriptHandler
variable {n w : Nat} {V A α β : Type}

inductive Exit (n w : Nat) (V α : Type) where
  | finish (result : Trace n (Closure α))
  | again (reply : Nat) (next : Args w V)

structure Program (n w : Nat) (V A α : Type) where
  accepts : Mark n → Nat → Args w V → Bool
  value : A → Args w V → Trace n (Closure α)
  arm : Mark n → Nat → Args w V → (Nat → Trace n A) → Exit n w V α

variable (p : Program n w V A α)

def lower : Handler n w V A (Closure α) where
  accepts := p.accepts
  value := p.value
  arm op x s k install :=
    match p.arm op x s k with
    | .finish t => t
    | .again a next => install a next

/-- A caller can inspect the result on every returning path, including
    replies to requests forwarded out of the handler. -/
def all (test : Closure α → Prop) (t : Trace n (Closure α)) :=
  t.Fits (fun _ => True) test

/-- Only normal returns and finishing arms contribute terminal sites. -/
def sites (test : Closure α → Prop) : Trace n A → Args w V → Prop
  | .ret v, s => all test (p.value v s)
  | .ask op x k, s =>
    if p.accepts op x s then
      match p.arm op x s k with
      | .finish t => all test t
      | .again a next => sites test (k a) next
    else ∀ a, sites test (k a) s

theorem exact (test : Closure α → Prop) (t : Trace n A) (s : Args w V) :
    all test (run (lower p) t s) ↔ sites p test t s := by
  induction t generalizing s with
  | ret => rfl
  | ask op x k ih =>
    rw [run,sites]
    by_cases h : p.accepts op x s = true
    · simp only [lower,h,↓reduceIte]
      cases p.arm op x s k with
      | finish => exact Iff.rfl
      | again a next => exact ih a next
    · simp only [lower,h]
      change (True ∧ ∀ a, all test (run (lower p) (k a) s)) ↔ _
      rw [true_and]
      exact forall_congr' fun a => ih a s

/-- The table can be assembled from completed arms and normal returns.
    No extra entry is necessary for a direct reinstallation. -/
theorem covered (test : Closure α → Prop)
    (normal : ∀ x s, all test (p.value x s))
    (done : ∀ op x s k t, p.accepts op x s = true →
      p.arm op x s k = .finish t → all test t)
    (t : Trace n A) (s : Args w V) : sites p test t s := by
  induction t generalizing s with
  | ret => exact normal _ _
  | ask op x k ih =>
    rw [sites]
    split
    · rename_i hit
      cases e : p.arm op x s k with
      | finish result => exact done op x s k result hit e
      | again a next => exact ih a next
    · exact fun a => ih a s

/-- Coverage of terminal tags suffices after any number of transfers,
    with the original tag and the entire environment passed to the caller. -/
theorem dispatch (tags : List Nat) (arms : Dispatch.Branches α β)
    (base : Nat) (r : Cells V) (t : Trace n A)
    (covered : sites p (fun v => v.tag ∈ tags) t (load base r)) :
    all (fun v => Dispatch.select tags id arms v = (arms v.tag).map (· v.fields))
      (execute (lower p) base t r) := by
  rw [ScriptHandlerState.compile]
  have h := (exact p _ _ _).mpr covered
  exact Trace.Fits.mono h (fun _ => id) (fun v hv => by simp [Dispatch.selected,hv])

end Fresh.ScriptEscape.Direct
