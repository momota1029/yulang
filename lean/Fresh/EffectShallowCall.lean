import Fresh.EffectRouteResidual

/-! A single shallow redex, after a match. The payload, reply,
    resumed value and final answer can all have different shapes.
    Only k and the payload extend the arm's lexical environment. -/
namespace Fresh.Effect.Shallow
variable {Γ : List Shape} {u v r a : Shape}

structure Call (E : Route.Language) (Γ : List Shape) (u v r a : Shape) where
  make : E Γ u
  rest : E (v :: Γ) r
  body : E (.plain v r :: u :: Γ) a

abbrev Raw := Call Source
abbrev Code := Call Plan

/-- Administrative lambdas introduce no new hiding. User lambdas and
    handlers in the three subexpressions retain their own annotations. -/
def expand (c : Raw Γ u v r a) : Source Γ a :=
  .app (.app (.fn .wildcard (.fn .wildcard c.body)) c.make :
    Source Γ (.plain (.plain v r) a)) (.fn .wildcard c.rest)

def build (c : Raw Γ u v r a) : Option (Code Γ u v r a) :=
  return ⟨← c.make.lower,← c.rest.lower,← c.body.lower⟩

def wrap (p : Plan (u :: Γ) a) : Plan Γ (.plain u a) :=
  .fn (if u.latent then .region .glob p else p)

def linked (c : Code Γ u v r a) : Plan Γ a :=
  .pipe (wrap c.rest) (.pipe c.make (wrap (wrap c.body)))

theorem lower_app (f : Source Γ (.plain u a)) (x : Source Γ u) :
    (Source.app f x : Source Γ a).lower = do
      let g ← f.lower
      let y ← x.lower
      return .pipe y g := by
  rw [Source.lower]
  cases f.lower <;> cases x.lower <;> first | rfl | simp [Source.apply?]

theorem lower_wrap (e : Source (u :: Γ) a) :
    (Source.fn .wildcard e).lower = e.lower.map wrap := by
  rw [Source.lower]
  cases e.lower <;> rfl

theorem erase (c : Raw Γ u v r a) : (expand c).lower = (build c).map linked := by
  rw [expand,lower_app,lower_app,lower_wrap,lower_wrap,lower_wrap,build]
  cases c.make.lower <;> cases c.rest.lower <;> cases c.body.lower <;> rfl

variable {n : Nat}

def inside (b : Bool) (p : Plan Γ a) :
    Layout (if b then Plan.region .glob p else p).sites n → Layout p.sites n := by
  cases b
  · exact id
  · exact nested

def inner (p : Plan (u :: Γ) a) (s : Layout (wrap p).sites n) : Layout p.sites n :=
  inside u.latent p s

theorem no_shift (z : Zone n) (i : Fin n) : enter z i .glob = z := by
  funext k j
  simp [enter,Permission.allows]

theorem wrap_run (p : Plan (u :: Γ) a) (s : Layout (wrap p).sites n) (z) (σ : Env n Γ) :
    (wrap p).lower.reference s z σ =
      .ret (fun y => p.lower.reference (inner p s) z (σ.put (a := u) (.ret y))) := by
  have eq (b : Bool) (s : Layout (if b then Plan.region .glob p else p).sites n) (y) :
      (if b then Plan.region .glob p else p).lower.reference s z (σ.put (a := u) (.ret y)) =
        p.lower.reference (inside b p s) z (σ.put (a := u) (.ret y)) := by
    cases b
    · rfl
    · change p.lower.reference (nested s) (enter z (s (0 : Fin (p.sites + 1))) .glob) _ = _
      rw [no_shift]
      rfl
  exact congrArg Trace.ret (funext (eq u.latent s))

def perform (make : Trace n (Val n u)) (k : Val n v → Run n r)
    (arm : Val n u → (Val n v → Run n r) → Run n a) : Run n a :=
  make.bind fun x => arm x k

def interpret (c : Code Γ u v r a) (s : Layout (linked c).sites n)
    (z : Zone n) (σ : Env n Γ) : Run n a :=
  let sf := left (right s)
  let sk := inner c.rest (left s)
  let sb := inner c.body (inner (wrap c.body) (right (right s)))
  perform (u := u) (v := v) (r := r) (a := a) (c.make.lower.reference sf z σ)
    (fun y => c.rest.lower.reference sk z (σ.put (a := v) (.ret y)))
    (fun x k => c.body.lower.reference sb z
      ((σ.put (a := u) (.ret x)).put (a := .plain v r) (.ret k)))

theorem correct (c : Code Γ u v r a) (s : Layout (linked c).sites n)
    (z) (σ : Env n Γ) : (linked c).lower.reference s z σ = interpret c s z σ := by
  simp only [linked,Plan.pipe,Expr.reference,wrap_run,Trace.bind,Trace.assoc]
  rfl

theorem machine (c : Code Γ u v r a) (s : Layout (linked c).sites n)
    (z) (σ : Env n Γ) :
    (linked c).lower.compile s z (σ.across root z) = cross root z a (interpret c s z σ) := by
  rw [← Expr.correct,correct]

theorem closed (c : Code [] u v r a) :
    (linked c).execute = interpret c id root Env.empty := by
  rw [Plan.execute,Expr.closed,correct]

end Fresh.Effect.Shallow
