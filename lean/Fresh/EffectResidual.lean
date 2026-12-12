import Fresh.EffectHygiene

/-! One resolved arm. Coverage is a syntactic fact. A guarded arm
    stays partial even when its test happens to be constantly true. -/
namespace Fresh.Effect

inductive Pattern where
  | total
  | partialArm (test : Nat → Bool)

def Pattern.matchesPayload : Pattern → Nat → Bool
  | .total => fun _ => true
  | .partialArm test => test

def Pattern.covers : Pattern → Bool
  | .total => true
  | .partialArm _ => false

variable {n : Nat}

def residual (input : Row n) (target : Mark n) (pat : Pattern) : Row n :=
  fun o => input o ∧ (o ≠ target ∨ pat.covers = false)

def remaining (input : Events n) (target : Mark n) (pat : Pattern) : Events n :=
  input.filter fun o => decide (o ≠ target) || !pat.covers

theorem remaining_exact (input : Events n) (target : Mark n) (pat : Pattern) (o) :
    o ∈ remaining input target pat ↔ residual (denotes input) target pat o := by
  simp [remaining,residual,denotes]

/-- The permission checks an arm over an imported action. It never
    requires the input to contain a matching request. -/
def checkArm (mask : Permission) (key : Key) (input : Events n) (pat : Pattern) :=
  if mask.allows key then some (remaining input (raw key) pat) else none

theorem checkArm_exact (mask : Permission) (key : Key) (input : Events n) (pat : Pattern) :
    (checkArm mask key input pat).isSome = true ↔ mask.allows key = true := by
  unfold checkArm
  cases mask.allows key <;> simp

theorem protected_remains (p : Zone n) (site : Fin n) (mask : Permission) (key : Key)
    (no : mask.allows key = false) (input : Row n) (pat : Pattern)
    (o : Mark n) (base : o.key = key) (zero : o.weight site = 0)
    (mem : input (move p (enter p site mask) o)) :
    residual input (raw key) pat (move p (enter p site mask) o) :=
  ⟨mem,.inl (denied _ _ _ _ (base.symm ▸ no) zero _)⟩

namespace Trace
variable {α β : Type} {t : Trace n α} {input values arms : Row n}
    {P : α → Prop} {Q : β → Prop}

/-- The arm may use all effects of the original continuation.
    Its own effects (including a rethrow) are never subtracted. -/
theorem Fits.handle_bound (h : t.Fits input P) (target : Mark n) (pat : Pattern)
    (value : α → Trace n β) (arm : Nat → (Nat → Trace n α) → Trace n β)
    (v : ∀ a, P a → (value a).Fits values Q)
    (op : ∀ x k, pat.matchesPayload x = true → (∀ y, (k y).Fits input P) →
      (arm x k).Fits arms Q) :
    (t.handle target pat.matchesPayload value arm).Fits
      (join (residual input target pat) (join values arms)) Q := by
  induction t with
  | ret a => exact (v a h).mono (fun _ m => .inr (.inl m)) (fun _ => id)
  | ask o x k ih =>
    rw [handle]
    split
    · rename_i hit
      exact (op x k hit.2 h.2).mono (fun _ m => .inr (.inr m)) (fun _ => id)
    · rename_i miss
      refine ⟨.inl ⟨h.1,?_⟩,fun y => ih y (h.2 y)⟩
      cases pat with
      | total => exact .inl fun e => miss ⟨e,rfl⟩
      | partialArm => exact .inr rfl

end Trace
end Fresh.Effect
