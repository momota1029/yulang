import Fresh.EffectTwiceTrace
import Fresh.EffectEchoSafety

/-! Eliminate a directly matched request into ordinary Source.
    The argument binding stores the closure itself. Its body is delayed
    until the continuation supplies a value. -/
namespace Fresh.Effect.Twice
open Interval.Named (Term)
variable {Γ : List Shape} {n : Nat}

def chain : Nat → Source (.atom :: EndoShape :: Γ) .atom
  | 0 => .var .here
  | m+1 => .app (.var (.next .here)) (chain m)

def response (f : Source Γ EndoShape) (t : Term) (m : Nat) : Source Γ EndoShape :=
  .endo t (.bind (.endo t f) (.fn .omitted (chain m)))

def chainPlan : Nat → Plan (.atom :: EndoShape :: Γ) .atom
  | 0 => .var .here
  | m+1 => .pipe (chainPlan m) (.var (.next .here))

def composePlan (m : Nat) : Plan (EndoShape :: Γ) EndoShape := .fn (chainPlan m)

def plan (p : Plan Γ EndoShape) (m : Nat) := p.bind (composePlan m)

theorem lower_chain (m) : (chain (Γ := Γ) m).lower = some (chainPlan m) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [chain,Source.lower,ih,Source.lower]; rfl

theorem lower (f : Source Γ EndoShape) (t m) :
    (response f t m).lower = f.lower.map (fun p => plan p m) := by
  simp only [response,Source.lower,lower_chain]
  cases f.lower <;> rfl

theorem sites (m) : (chainPlan (Γ := Γ) m).sites = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => exact ih

theorem chain_run (m) (s : Layout (chainPlan (Γ := Γ) m).sites n) (z)
    (σ : Env n Γ) (f : Fn n) (x : Nat) :
    (chainPlan m).lower.compile s z ((σ.put (a := EndoShape) (.ret f)).put (a := .atom) (.ret x)) = power f m x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change ((chainPlan m).lower.compile (left s) z ((σ.put (a := EndoShape) (.ret f)).put (a := .atom) (.ret x))).bind f = _
    erw [ih]
    rfl

theorem compose_run (m) (s : Layout (composePlan (Γ := Γ) m).sites n)
    (z) (σ : Env n Γ) (f : Fn n) :
    (composePlan m).lower.compile s z (σ.put (.ret f)) = .ret (power f m) := by
  apply congrArg Trace.ret
  funext x
  exact chain_run m s z σ f x

theorem plan_run (p : Plan Γ EndoShape) (m) (s : Layout (plan p m).sites n)
    (z) (σ : Env n Γ) :
    (plan p m).lower.compile s z σ =
      (p.lower.compile (left s) z σ).bind (fun f => .ret (power f m)) := by
  simp only [plan,Plan.bind,Expr.compile]
  apply congrArg (Trace.bind _)
  funext f
  exact compose_run _ _ _ _ f

/-- Correct under every enclosing environment, including all answers
    to effects that arise while constructing f, and all later uses. -/
theorem eliminate {β : Type} (p : Plan Γ EndoShape) (m) (s : Layout (plan p m).sites n)
    (z) (σ : Env n Γ) (target : Mark n) (resume : Fn n → Trace n β) :
    Events.handle target m
       (Events.send target resume (p.lower.compile (left s) z σ)) =
      Events.lift (((plan p m).lower.compile s z σ).bind resume) := by
  erw [Events.handled,plan_run,Trace.assoc]
  rfl

theorem twice_run (p : Plan Γ EndoShape) (s : Layout (plan p 2).sites n)
    (z) (σ : Env n Γ) (x : Nat) :
    ((plan p 2).lower.compile s z σ).bind (fun f => f x) =
      (p.lower.compile (left s) z σ).bind (fun f => (f x).bind f) := by
  erw [plan_run,Trace.assoc]
  rfl

end Fresh.Effect.Twice
