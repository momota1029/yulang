import Fresh.EffectShallowPort

/-! Check the resumed value and final answer against separate types.
    The identity ascription adds no sites or effects. -/
namespace Fresh.Effect.Shallow
open Interval
open Named (Term)
variable {Γ : List Shape} {n : Nat}

def require (t : Term) (e : Source Γ .atom) : Source Γ .atom :=
  .app (.endo t (.fn .omitted (.var .here))) e

def identityPlan (p : Plan Γ .atom) : Plan Γ .atom :=
  .pipe p (.fn (.var .here))

theorem require_lower (t) (e : Source Γ .atom) :
    (require t e).lower = e.lower.map identityPlan := by
  rw [require,lower_app]
  cases e.lower <;> rfl

theorem identity_run (p : Plan Γ .atom) (s : Layout (identityPlan p).sites n)
    (z) (σ : Env n Γ) :
    (identityPlan p).lower.reference s z σ = p.lower.reference s z σ :=
  Trace.bind_ret _

abbrev Site := InputCall [] .atom .atom
abbrev Binary := Compiled [] .atom .atom

def constrain (c : Site) (r a : Term) : Site :=
  ⟨c.make,require r c.rest,require a c.body⟩

def decorated (p : Binary) : Binary :=
  ⟨p.make,identityPlan p.rest,identityPlan p.body⟩

theorem build_constrain (c : Site) (r a) :
    build (constrain c r a) = (build c).map decorated := by
  simp only [build,constrain,require_lower]
  cases c.make.lower <;> cases c.rest.lower <;> cases c.body.lower <;> rfl

theorem unchanged (p : Binary) (s : Layout (plan p).sites n) (z) (σ : Env n []) :
    run (decorated p) s z σ = run p s z σ := by
  unfold run perform
  dsimp only [decorated]
  simp only [identity_run]
  rfl

theorem erased_result (c : Site) (t r a) :
    (source (constrain c r a) t).lower = (build c).map (fun p => plan (decorated p)) := by
  rw [erased,build_constrain,Option.map_map]
  rfl

theorem actual (p : Binary) :
    (plan (decorated p)).execute = run p id root Env.empty := by
  rw [execute]
  exact unchanged p _ _ _

end Fresh.Effect.Shallow
