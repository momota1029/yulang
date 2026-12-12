import Fresh.EffectRecPlan

/-! For finite assignments this judgment recovers the previous
    typing rules and their shallow operational safety theorem. -/
namespace Fresh.Effect.Branch.Regular
variable {n : Nat}

def simple : Profile Unit := ⟨(),fun _ => true,fun _ => false⟩

theorem int_point (x : Point) : simple.numeric (symbol x) = decide (x = .int ()) := by
  cases x <;> rfl

theorem bool_point (x : Point) : simple.boolean (symbol x) = decide (x ∈ booleans) := by
  cases x with
  | bit b => cases b <;> rfl
  | _ => rfl

theorem meets_finite (θ t) :
    simple.Meets (finite θ) t ↔ Open.Test.check θ t = true := by
  have e : simple.integer = () := rfl
  have nil (xs : Domain) : xs = [] ↔ ∀ p, p ∉ xs := by
    cases xs with
    | nil => simp
    | cons p xs =>
      exact ⟨fun h => by contradiction,fun h => False.elim (h p (.head _))⟩
  cases t <;> simp only [Profile.Meets,e,lower_exact,int_point,bool_point,Open.Test.check,
    List.all_eq_true,decide_eq_true_eq,nil,Bool.false_eq_true]

theorem fits_finite (p : Open.Plan n) (θ) :
    simple.Fits p (finite θ) ↔ p.tests.all (Open.Test.check θ) = true := by
  simp only [Profile.Fits,meets_finite,List.all_eq_true]

theorem close_exact (p : Open.Plan n) (a t) :
    p.close a = some t ↔ simple.Fits p (finite a.vals) ∧ p.out.read a = t := by
  rw [fits_finite,Open.Plan.close]
  split <;> simp_all only [Option.some.injEq,true_and,false_and,reduceCtorEq]

theorem term_iff (x : Term n) (Γ a t) :
    x.Typing (Open.Frame.read Γ a) t ↔ simple.Fits (Open.plan x Γ) (finite a.vals) ∧
      (Open.plan x Γ).out.read a = t := by
  rw [← Open.exact,close_exact]

theorem catch_iff (z : Zone n) (m) (os : OpArms n) (vs : ValueArms n)
    (Γ r a t) :
    (handler z m os.compile vs.compile).Typing (Open.Frame.read Γ a) (Open.Result.read a r) t ↔
      simple.Fits (Open.catchPlan z m os vs Γ r) (finite a.vals) ∧
        (Open.catchPlan z m os vs Γ r).out.read a = t := by
  rw [← Open.catch_exact,close_exact]

theorem safe {x : Term n} {Γ a σ} (fit : simple.Fits (Open.plan x Γ) (finite a.vals))
    (ok : Branch.Valid (Γ.read a) σ) :
    ((Open.plan x Γ).out.read a).OK (x.run σ) :=
  x.safety ((term_iff ..).mpr ⟨fit,rfl⟩) ok

end Fresh.Effect.Branch.Regular
