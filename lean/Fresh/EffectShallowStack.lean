import Fresh.EffectShallowEvent

/-! Semantic contracts for arms whose resumption can itself suspend.
    Each invocation chooses one predicate T. Its payload and the
    function returned to its continuation must preserve that same T. -/
namespace Fresh.Effect.Shallow
open Twice (Fn)
open Twice.Events (lift)
open Route (Event Frame Stack cover)
variable {n h : Nat} {α β : Type}

def seq : Event n h α → (α → Event n h β) → Event n h β
  | .ret x, next => next x
  | .ask o x k, next => .ask o x fun i => seq (k i) next
  | .invoke o f k, next => .invoke o f fun g => seq (k g) next

theorem seq_lift (x : Trace n α) (f : α → Trace n β) :
    seq (h := h) (lift x) (fun y => lift (f y)) = lift (x.bind f) := by
  induction x with
  | ret => rfl
  | ask _ _ _ ih => simp only [lift,seq,Trace.bind,ih]

structure Effects (n h : Nat) where
  ordinary : Row n
  higher : Row h

def Endo (latent : Row n) (T : Nat → Prop) (f : Fn n) :=
  ∀ x, T x → (f x).Fits latent T

def Fits (latent : Row n) (rows : Effects n h) (P : α → Prop) : Event n h α → Prop
  | .ret x => P x
  | .ask o _ k => rows.ordinary o ∧ ∀ i, Fits latent rows P (k i)
  | .invoke o f k => rows.higher o ∧ ∃ T, Endo latent T f ∧
      ∀ g, Endo latent T g → Fits latent rows P (k g)

variable {l : Row n} {r s t : Effects n h} {P : α → Prop} {Q : β → Prop}

theorem Fits.seq {x : Event n h α} {next : α → Event n h β} (ok : Fits l r P x)
    (step : ∀ a, P a → Fits l r Q (next a)) : Fits l r Q (Shallow.seq x next) := by
  induction x with
  | ret => exact step _ ok
  | ask _ _ _ ih => exact ⟨ok.1,fun i => ih i (ok.2 i)⟩
  | invoke _ _ _ ih =>
    obtain ⟨mem,T,fn,k⟩ := ok
    exact ⟨mem,T,fn,fun g good => ih g (k g good)⟩

theorem fits_lift (l : Row n) (r : Effects n h) (P : α → Prop) (x : Trace n α) :
    Fits l r P (lift x) ↔ x.Fits r.ordinary P := by
  induction x with
  | ret => rfl
  | ask _ _ _ ih => simp only [lift,Fits,Trace.Fits,ih]

theorem Fits.closed {x : Event n h α} (ok : Fits l r P x)
    (none : ∀ o, ¬ r.higher o) (escape : Escape n h α) :
    x = lift (project escape x) ∧ (project escape x).Fits r.ordinary P := by
  have eq : x = lift (project escape x) := by
    induction x with
    | ret => rfl
    | ask _ _ _ ih =>
      simp only [project,lift]
      exact congrArg _ (funext fun i => ih i (ok.2 i))
    | invoke => exact False.elim (none _ ok.1)
  exact ⟨eq,(fits_lift l r P _).mp (eq ▸ ok : Fits l r P (lift (project escape x)))⟩

abbrev Layer (n h : Nat) (α : Type) := Frame h (Handler n h α)

def resumeRows (m : Route.Mode) (r s : Effects n h) :=
  match m with
  | .shallow => r
  | .reinstall => s

def Accepts (l : Row n) (P : α → Prop) (r s : Effects n h) (a : Handler n h α) :=
  ∀ T f, Endo l T f → ∀ k, (∀ g, Endo l T g → Fits l r P (k g)) → Fits l s P (a f k)

structure Checked (l : Row n) (P : α → Prop) (r s : Effects n h) (b : Layer n h α) : Prop where
  ordinary : ∀ o, r.ordinary o → s.ordinary o
  pass : ∀ o, o ≠ b.target → r.higher o → s.higher o
  arm : Accepts l P (resumeRows b.mode r s) s b.arm

theorem Checked.safe {b : Layer n h α} (frame : Checked l P r s b)
    {x : Event n h α} (ok : Fits l r P x) : Fits l s P (cover applyArm b x) := by
  induction x with
  | ret => exact ok
  | ask _ _ _ ih => exact ⟨frame.ordinary _ ok.1,fun i => ih i (ok.2 i)⟩
  | invoke o f k ih =>
    obtain ⟨mem,T,fn,next⟩ := ok
    rw [cover]
    split
    · have arm := frame.arm
      cases mode : b.mode <;> rw [mode] at arm
      · exact arm T f fn k next
      · exact arm T f fn _ fun g good => ih g (next g good)
    · exact ⟨frame.pass _ (by assumption) mem,T,fn,fun g good => ih g (next g good)⟩

inductive Checks (l : Row n) (P : α → Prop) :
    Effects n h → Stack h (Handler n h α) → Effects n h → Prop where
  | nil {r : Effects n h} : Checks l P r [] r
  | cons {r s t : Effects n h} {b bs} : Checked l P r s b → Checks l P s bs t → Checks l P r (b :: bs) t

theorem Checks.safe {bs} (stack : Checks l P r bs t) {x : Event n h α}
    (ok : Fits l r P x) : Fits l t P (Route.run applyArm bs x) := by
  induction stack generalizing x with
  | nil => exact ok
  | cons frame _ ih => exact ih (frame.safe ok)

end Fresh.Effect.Shallow
