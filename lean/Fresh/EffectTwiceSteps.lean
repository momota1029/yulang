import Fresh.EffectTwiceCheck

/-! A sequence of resolved calls to a single operation. Each continuation
    binds the returned closure and may use it when producing later payloads.
    The recursive handler explicitly reinstalls itself around each k. -/
namespace Fresh.Effect.Twice
variable {n : Nat} {α : Type}

namespace Events

def issue {h} (o : Mark h) (k : Fn n → Events n α h) : Trace n (Fn n) → Events n α h
  | .ret f => .invoke o f k
  | .ask p x next => .ask p x fun i => issue o k (next i)

def loop {h} (target : Mark h) (m : Nat) : Events n α h → Events n α h
  | .ret x => .ret x
  | .ask o x k => .ask o x fun y => loop target m (k y)
  | .invoke o f k =>
    if o = target then loop target m (k (power f m))
    else .invoke o f fun g => loop target m (k g)

theorem loop_lift {h} (target : Mark h) (m) (x : Trace n α) :
    loop target m (lift x) = lift x := by
  induction x with
  | ret => rfl
  | ask _ _ _ ih => simp only [lift,loop,ih]

theorem loop_issue {h} (target : Mark h) (m) (make : Trace n (Fn n))
    (k : Fn n → Events n α h) (next : Fn n → Trace n α)
    (ih : ∀ f, loop target m (k f) = lift (next f)) :
    loop target m (issue target k make) = lift (make.bind fun f => next (power f m)) := by
  induction make with
  | ret => simp only [issue,loop,ite_true,ih,Trace.bind]
  | ask _ _ _ step => simp only [issue,loop,lift,Trace.bind,step]

theorem loop_miss {o target : Mark n} (ne : o ≠ target) (m) (make : Trace n (Fn n))
    (k : Fn n → Events n α) (stay : ∀ f, loop target m (k f) = k f) :
    loop target m (issue o k make) = issue o k make := by
  induction make with
  | ret => simp only [issue,loop,ne,ite_false,stay]
  | ask _ _ _ ih => simp only [issue,loop,ih]

end Events

inductive Steps : List Shape → Shape → Type where
  | done (p : Plan Γ a) : Steps Γ a
  | invoke (p : Plan Γ EndoShape) (tail : Steps (EndoShape :: Γ) a) : Steps Γ a

namespace Steps
variable {Γ : List Shape} {a : Shape}

def lower (m : Nat) {Γ a} : Steps Γ a → Plan Γ a
  | .done p => p
  | .invoke p tail => .bind (plan p m) (tail.lower m)

theorem sites_eq (x : Steps Γ a) (m l) :
    (x.lower m).sites = (x.lower l).sites := by
  induction x with
  | done => rfl
  | invoke _ _ ih => simp only [lower,Plan.bind,plan,composePlan,Plan.fn,sites,ih]

/-- m indexes the size of the layout only. In particular no power
    or composition is performed at an unhandled invocation. -/
def emit (m : Nat) (o : Mark n) {Γ a} (x : Steps Γ a) :
    Layout (x.lower m).sites n → Zone n → Env n Γ → Events n (Val n a) :=
  match x with
  | .done p => fun s z σ => Events.lift (p.lower.compile s z σ)
  | .invoke p tail => fun s z σ =>
    Events.issue o (fun g => emit m o tail (right s) z (σ.put (a := EndoShape) (.ret g)))
      (p.lower.compile (left (left s)) z σ)

theorem correct (x : Steps Γ a) (m : Nat) (o : Mark n)
    (s : Layout (x.lower m).sites n) (z) (σ : Env n Γ) :
    Events.loop o m (x.emit m o s z σ) =
      Events.lift ((x.lower m).lower.compile s z σ) := by
  induction x with
  | done => exact Events.loop_lift _ _ _
  | invoke p tail ih =>
    change Events.loop o m (Events.issue o _ _) =
      Events.lift (((plan p m).lower.compile (left s) z σ).bind fun g =>
        (tail.lower m).lower.compile (right s) z (σ.put (a := EndoShape) (.ret g)))
    erw [plan_run,Trace.assoc]
    exact Events.loop_issue o m _ _
      (fun g => (tail.lower m).lower.compile (right s) z (σ.put (a := EndoShape) (.ret g)))
      (fun g => ih (right s) (σ.put (a := EndoShape) (.ret g)))

/-- A second loop cannot consume a protected batch, even after
    arbitrary replies to the preceding first-order effects. -/
theorem unchanged (x : Steps Γ a) (m k) {o target : Mark n} (ne : o ≠ target)
    (s : Layout (x.lower k).sites n) (z) (σ : Env n Γ) :
    Events.loop target m (x.emit k o s z σ) = x.emit k o s z σ := by
  induction x with
  | done => exact Events.loop_lift _ _ _
  | invoke p tail ih =>
    apply Events.loop_miss ne
    exact fun g => ih (right s) (σ.put (a := EndoShape) (.ret g))

theorem closed (x : Steps [] a) (m) (key : Key) :
    Events.loop (raw key) m (x.emit m (raw key) id root Env.empty) =
      Events.lift (x.lower m).execute :=
  x.correct _ _ _ _ _

end Steps
end Fresh.Effect.Twice
