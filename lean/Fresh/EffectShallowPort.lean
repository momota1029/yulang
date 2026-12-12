import Fresh.EffectShallowCall

/-! The matched higher-order operation carries a function in both
    directions. Type ascriptions on both crossings are erased by the
    existing Source lowering. k itself is a value, never a template for
    reinstalling the matched handler. -/
namespace Fresh.Effect.Shallow
open Interval.Named (Term)
variable {Γ : List Shape} {r a : Shape} {n : Nat}

abbrev K (r : Shape) := Shape.plain EndoShape r
abbrev RequestBody (Γ : List Shape) (r a : Shape) := Source (K r :: EndoShape :: Γ) a
abbrev InputCall (Γ : List Shape) (r a : Shape) := Raw Γ EndoShape EndoShape r a
abbrev Compiled (Γ : List Shape) (r a : Shape) := Code Γ EndoShape EndoShape r a

def gate (t : Term) (k : Source Γ (K r)) : Source Γ (K r) :=
  .app (.fn .wildcard (.fn .wildcard
    (.app (.var (.next .here)) (.endo t (.var .here)) : Source _ r) :
      Source _ (K r)) : Source _ (.plain (K r) (K r))) k

def gatePlan (k : Plan Γ (K r)) : Plan Γ (K r) :=
  .pipe k (wrap (wrap (.pipe (.var .here) (.var (.next .here)))))

theorem lower_gate (t) (k : Source Γ (K r)) :
    (gate t k).lower = k.lower.map gatePlan := by
  rw [gate,lower_app,lower_wrap,lower_wrap,lower_app,Source.lower,Source.lower,Source.lower]
  cases k.lower <;> rfl

def source (c : InputCall Γ r a) (t : Term) : Source Γ a :=
  .app (.app (.fn .wildcard (.fn .wildcard c.body)) (.endo t c.make) : Source Γ (.plain (K r) a))
    (gate t (.fn .wildcard c.rest))

def plan (c : Compiled Γ r a) : Plan Γ a :=
  .pipe (gatePlan (wrap c.rest)) (.pipe c.make (wrap (wrap c.body)))

theorem erased (c : InputCall Γ r a) (t) :
    (source c t).lower = (build c).map plan := by
  rw [source,lower_app,lower_gate,lower_wrap,lower_app,lower_wrap,lower_wrap,Source.lower,build]
  cases c.make.lower <;> cases c.rest.lower <;> cases c.body.lower <;> rfl

theorem gate_run (k : Plan Γ (K r)) (s : Layout (gatePlan k).sites n)
    (z) (σ : Env n Γ) :
    (gatePlan k).lower.reference s z σ = k.lower.reference (left s) z σ := by
  simp only [gatePlan,Plan.pipe,Expr.reference,wrap_run,Trace.bind]
  exact Trace.bind_ret _

def run (c : Compiled Γ r a) (s : Layout (plan c).sites n)
    (z : Zone n) (σ : Env n Γ) : Run n a :=
  let sf := left (right s)
  let sk := inner c.rest (left (left s))
  let sb := inner c.body (inner (wrap c.body) (right (right s)))
  perform (u := EndoShape) (v := EndoShape) (r := r) (a := a) (c.make.lower.reference sf z σ)
    (fun g => c.rest.lower.reference sk z (σ.put (a := EndoShape) (.ret g)))
    (fun f k => c.body.lower.reference sb z
      ((σ.put (a := EndoShape) (.ret f)).put (a := K r) (.ret k)))

theorem plan_run (c : Compiled Γ r a) (s : Layout (plan c).sites n)
    (z) (σ : Env n Γ) : (plan c).lower.reference s z σ = run c s z σ := by
  unfold plan
  simp only [Plan.pipe,Expr.reference,wrap_run,Trace.bind,Trace.assoc]
  erw [gate_run]
  simp only [wrap_run,Trace.bind]
  rfl

theorem execute (c : Compiled [] r a) :
    (plan c).execute = run c id root Env.empty := by
  rw [Plan.execute,Expr.closed,plan_run]

end Fresh.Effect.Shallow
