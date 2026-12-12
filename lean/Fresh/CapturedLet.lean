import Fresh.CapturedMethod
import Fresh.CaptureLet

/-!
A pure function λy. body with an outer path (root x).k₁…kₙ available in
the body. At its top level, #0 is y, #1 the result of the path, #2 the
captured input x. The remaining entries come from the outer environment.
-/
namespace Fresh.CapturedMethod
open Deferred Associated Capture

def resultType : Evidence → Ty
  | .last a => a.ty
  | .link _ _ rest => resultType rest

structure Definition where
  catalog : Catalog
  group : Group
  query : Query
  slot : Nat
  env : List Symbolic
  body : Raw

namespace Definition

def outer (f : Definition) : List Symbolic := .param f.slot :: f.env

def capture (f : Definition) (ρ : Assignment) (w : Context) :=
  resolveAt f.catalog f.group f.query (w.atInput (ρ f.slot))

def scheme (f : Definition) (a : Evidence) :=
  prepare (.ground (resultType a) :: f.outer) (.lam f.body)

/-- Discharge the residual path once at the enclosing instantiation.
    The inner argument is fresh for the RHS and for every use. -/
def run (f : Definition) (ρ : Assignment) (w : Context)
    (rhs : List Input) (uses : List (List Input)) : Option (Evidence × List Ty) := do
  let a ← f.capture ρ w
  let ts ← (f.scheme a).run ρ rhs uses
  return (a, ts)

def Admits (f : Definition) (ρ : Assignment) (w : Context) (a : Evidence) (ts : List Ty) :=
  ∃ rhs uses u us, f.run ρ w rhs uses = some (a, u :: us) ∧ Fits us ts

/-- The direct check replays the lookup and the annotated body at each
    position. It gets the full assignment, including the local variables. -/
def direct (f : Definition) (ρ : Assignment) (w : Context) (xs : List Input) :
    Option (Evidence × Ty) := do
  let σ := extend (first f.outer) ρ xs
  let a ← f.capture σ w
  if xs.length = (Raw.lam f.body).slots then
    let t ← infer (resultType a :: concrete σ f.outer) (decorate (assign xs) 0 (.lam f.body))
    return (a,t)
  else none

theorem capture_fixed (f : Definition) (ρ w xs) :
    f.capture (extend (first f.outer) ρ xs) w = f.capture ρ w := by
  have m : f.slot ∈ captured f.outer := by simp [captured, outer, refs]
  simp only [capture, shared_slot m]

theorem run_order {f : Definition} {g : Group} (same : ∀ r, r ∈ f.group ↔ r ∈ g)
    (ρ w rhs uses) :
    f.run ρ w rhs uses = ({f with group := g} : Definition).run ρ w rhs uses := by
  simp only [run, capture, resolveAt, select_order f.catalog f.query same]
  rfl

private theorem direct_eq (f : Definition) (ρ w xs) :
    f.direct ρ w xs = (f.capture ρ w).bind fun a =>
      ((synth (resultType a :: concrete ρ f.outer) (.lam f.body)).instantiate xs).map
        (fun t => (a,t)) := by
  simp only [direct, capture_fixed, concrete_fixed]
  cases f.capture ρ w with
  | none => rfl
  | some a =>
    by_cases h : xs.length = (Raw.lam f.body).slots
    · simp [h, instantiate_eq _ _ xs h, Option.map_eq_bind, Function.comp_def]
    · simp [Scheme.instantiate, synth, h]

/-- The same proof object, including all intermediate impls and associated
    results, is valid at every use. Equality includes failed lookups,
    failed body checks and the empty list of uses. -/
theorem replay (f : Definition) (ρ w rhs uses) :
    (f.run ρ w rhs uses).map (fun (a, ts) => ts.map fun t => (a,t)) =
      (rhs :: uses).mapM (f.direct ρ w) := by
  rw [show f.direct ρ w = _ from funext (direct_eq f ρ w)]
  simp only [run, scheme, run_eq, concrete, List.map_cons, Symbolic.eval]
  cases f.capture ρ w with
  | none => simp [List.mapM_cons]
  | some a =>
    let s := synth (resultType a :: concrete ρ f.outer) (.lam f.body)
    have lift (ws : List (List Input)) :
        (ws.mapM s.instantiate).map (List.map (fun t => (a,t))) =
          ws.mapM (fun xs => (s.instantiate xs).map fun t => (a,t)) := by
      induction ws with
      | nil => rfl
      | cons x xs ih =>
        rw [List.mapM_cons, List.mapM_cons (l := xs) (f := fun ys =>
          (s.instantiate ys).map fun t => (a,t)), ← ih]
        cases s.instantiate x <;> cases xs.mapM s.instantiate <;> rfl
    refine Eq.trans ?_ (lift (rhs :: uses))
    change ((do let ts ← (rhs :: uses).mapM s.instantiate; pure (a, ts)) : Option (Evidence × List Ty)).map _ = _
    cases (rhs :: uses).mapM s.instantiate <;> rfl

/-- An inner let cannot choose a different path witness by specializing
    its arguments or by changing the number of uses. -/
theorem same_evidence {f : Definition} {ρ w rhs uses a ts rhs' uses' b us}
    (h : f.run ρ w rhs uses = some (a,ts))
    (h' : f.run ρ w rhs' uses' = some (b,us)) : a = b := by
  simp [run, Option.bind_eq_some_iff] at h h'
  exact Option.some.inj (h.1.symm.trans h'.1)

theorem let_exact (f : Definition) (ρ w a ts) :
    f.Admits ρ w a ts ↔
      (∃ p, Selected f.catalog f.group f.query p ∧
        Served f.catalog f.query.last (w.atInput (ρ f.slot)) p a) ∧
      (∃ u, Derives (fun _ => True) (resultType a :: concrete ρ f.outer) (.lam f.body) u) ∧
      ∀ t ∈ ts, Derives (fun _ => True) (resultType a :: concrete ρ f.outer) (.lam f.body) t := by
  rw [← resolve_exact]
  have same : f.Admits ρ w a ts ↔
      f.capture ρ w = some a ∧ (f.scheme a).Admits ρ ts := by
    simp only [Admits, Package.Admits]
    constructor
    · rintro ⟨rhs, uses, u, us, ok, fits⟩
      simp [run, Option.bind_eq_some_iff] at ok
      exact ⟨ok.1, rhs, uses, u, us, ok.2, fits⟩
    · rintro ⟨ha, rhs, uses, u, us, ok, fits⟩
      exact ⟨rhs, uses, u, us, by simp [run, ha, ok], fits⟩
  rw [same, scheme, Capture.let_exact]
  rfl

end Definition
end Fresh.CapturedMethod
