import Fresh.EffectShallowQuery

/-! Row inference through a matched call. The body receives the two
    latent transformers. It can discard one, store it in a local
    function, call it several times or handle its effects. -/
namespace Fresh.Effect.Shallow
variable {n : Nat} {Γ : List Shape} {u a : Shape}

theorem empty_merge (x : Groups n) : Groups.empty.merge x = x := by
  cases x
  rfl

theorem merge_empty (x : Groups n) : x.merge .empty = x := by
  cases x
  simp [Groups.merge,Groups.empty]

theorem glob (z : Place n) (j : Fin n) : z.entered j .glob = z := by
  funext k l
  simp [Place.entered,Permission.admits,Permission.allows]

theorem infer_wrap (p : Plan (u :: Γ) a) (s : Layout (wrap p).sites n)
    (z : Place n) (δ : Facts n Γ) :
    (wrap p).infer s z δ = pureVal (a := .plain u a)
      (fun y => p.infer (inner p s) z (δ.put (a := u) (pureVal y))) := by
  have eq (b : Bool) (s : Layout (if b then Plan.region .glob p else p).sites n) (y) :
      (if b then Plan.region .glob p else p).infer s z (δ.put (a := u) (pureVal y)) =
        p.infer (inside b p s) z (δ.put (a := u) (pureVal y)) := by
    cases b
    · rfl
    · change p.infer (nested s) (z.entered (s (0 : Fin (p.sites + 1))) .glob) _ = _
      rw [glob]
      rfl
  exact congrArg (pureVal (a := .plain u a)) (funext (eq u.latent s))

theorem infer_identity (p : Plan Γ .atom) (s : Layout (identityPlan p).sites n)
    (z : Place n) (δ : Facts n Γ) :
    (identityPlan p).infer s z δ = p.infer s z δ := by
  simp only [identityPlan,Plan.pipe,Plan.fn,Plan.var,seqRows,pureVal,Facts.put,
    empty_merge,merge_empty]
  rfl

abbrev ArmPlan := Plan [K .atom,EndoShape] .atom

def outgoing (body : ArmPlan) (s : Layout body.sites n) (z : Place n)
    (f : Abstract n EndoShape) (k : Abstract n (K .atom)) : Groups n :=
  (body.infer s z ((Facts.empty.put (a := EndoShape) (pureVal f)).put
    (a := K .atom) (pureVal k))).1

namespace Binary
variable (p : Binary)

def tail (s : Layout (plan p).sites n) (z : Place n) : Abstract n (K .atom) :=
  fun g => p.rest.infer (inner p.rest (left (left s))) z
    (Facts.empty.put (a := EndoShape) (pureVal g))

def effects (s : Layout (plan p).sites n) (z : Place n) : Groups n :=
  let payload := p.make.infer (left (right s)) z Facts.empty
  let sb := inner p.body (inner (wrap p.body) (right (right s)))
  payload.1.merge (outgoing p.body sb z payload.2 (p.tail s z))

theorem rows_eq : (plan (decorated p)).rows = p.effects id (home _) := by
  unfold Plan.rows Plan.summary plan
  simp only [gatePlan,decorated,Plan.pipe,infer_wrap,seqRows,pureVal,Plan.var,Facts.put,
    empty_merge,merge_empty]
  simp only [infer_identity]
  rfl

end Binary
end Fresh.Effect.Shallow
