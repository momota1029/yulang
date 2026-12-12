import Fresh.EffectOpenCatch

namespace Fresh.Effect.Branch.Open
variable {n : Nat}

mutual
  def generate : (x : Term n) → Builder x.compile
    | .lit x => .lit x
    | .var i => .var i
    | .bind x y => .bind (generate x) (generate y)
    | .tagged name x => .tagged name (generate x)
    | .isZero x => .isZero (generate x)
    | .send o b => .send o b
    | .resume i y => .resume i y
    | .resumeVar i j => .resumeVar i j
    | .casesOf x arms => .casesOf (generate x) (values arms)
    | .handle x z mask ops vals =>
      .catchWith (generate x) (handling z mask (operations ops) (values vals))

  def values : (as : ValueArms n) → Table as.compile
    | .nil => .nil
    | .cons p b none tail =>
      .cons (arm ⟨p,b.compile,none⟩ (generate b) (.lit (.bit true))) (values tail)
    | .cons p b (some g) tail =>
      .cons (arm ⟨p,b.compile,some g.compile⟩ (generate b) (generate g)) (values tail)

  def operations : (as : OpArms n) → Operations as.compile
    | .nil => .nil
    | .cons k l b none tail =>
      let op : Operation n := ⟨k,l,b.compile,none⟩
      .cons op (arm op.arm (generate b) (.lit (.bit true))) (operations tail)
    | .cons k l b (some g) tail =>
      let op : Operation n := ⟨k,l,b.compile,some g.compile⟩
      .cons op (arm op.arm (generate b) (generate g)) (operations tail)
end

def plan (x : Term n) (Γ : Frame n) := (generate x).build Γ

theorem specialize (x : Term n) (Γ a) : (plan x Γ).close a = x.infer (Γ.read a) :=
  (generate x).correct Γ a

theorem exact (x : Term n) (Γ a s) :
    (plan x Γ).close a = some s ↔ x.Typing (Γ.read a) s := by
  rw [specialize,Term.exact]

theorem rejects (x : Term n) (Γ a) :
    (plan x Γ).close a = none ↔ ¬ ∃ s, x.Typing (Γ.read a) s := by
  rw [specialize,Term.rejects]

theorem safety {x : Term n} {Γ a s σ} (ok : (plan x Γ).close a = some s)
    (valid : Valid (Γ.read a) σ) : s.OK (x.run σ) :=
  x.safety ((exact ..).mp ok) valid

def catchPlan (z : Zone n) (m) (ops : OpArms n) (vs : ValueArms n) :=
  (handling z m (operations ops) (values vs)).build

theorem catch_exact (z : Zone n) (m ops vs Γ s a t) :
    (catchPlan z m ops vs Γ s).close a = some t ↔
      (handler z m ops.compile vs.compile).Typing (Γ.read a) (s.read a) t := by
  rw [catchPlan,Handling.correct,Handler.exact]

theorem catch_safe {z : Zone n} {m ops vs Γ s a t σ input}
    (ok : (catchPlan z m ops vs Γ s).close a = some t)
    (valid : Valid (Γ.read a) σ) (fits : (s.read a).OK input) :
    t.OK ((handler z m ops.compile vs.compile).run σ input) := by
  rw [catchPlan,Handling.correct] at ok
  exact Handler.inferred _ ok valid fits

end Fresh.Effect.Branch.Open
