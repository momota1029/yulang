import Fresh.EffectOpenSystem

namespace Fresh.Effect.Branch.Open
open Interval
variable {n : Nat}

namespace Plan
variable (p : Plan n)

theorem principal (names a base ds v ρ) :
    (∃ out, p.infer names a base ds v = some out ∧ Center.Admits v out ρ) ↔
    p.Solution names a base ds v ρ := by
  unfold infer Solution
  split
  · rename_i ok
    rw [Center.principal]
    simp only [ok,true_and]
  · rename_i no
    simp [no]

theorem feasible (names a base ds v) :
    (∃ out, p.infer names a base ds v = some out) ↔
    ∃ ρ, p.Solution names a base ds v ρ := by
  unfold infer Solution
  split
  · rename_i ok
    simp only [Center.infer_exact,ok,true_and]
  · rename_i no
    simp [no]

variable {p : Plan n} {names a base ds v out}

theorem table (ok : p.infer names a base ds v = some out) (ρ) :
    Center.Admits v out ρ ↔ p.Solution names a base ds v ρ := by
  rw [← p.principal,ok]
  simp

theorem extend (ok : p.infer names a base ds v = some out) (extra) :
    (∃ ρ, Center.extend v out extra = some ρ) ↔
    ∃ ρ, p.Solution names a base ds v ρ ∧ Center.Satisfies v extra ρ := by
  unfold infer at ok
  split at ok
  · rename_i h
    rw [Center.extend_exact ok]
    simp only [Solution,h,true_and,Center.Satisfies,List.forall_mem_append]
  · contradiction

theorem typed (x : Term n) (Γ) {ρ} (rep : Represents names a.vals v ρ) :
    (plan x Γ).Solution names a base ds v ρ ↔
    (∃ s, x.Typing (Γ.read a) s) ∧ Center.Satisfies v base ρ ∧ Meets ds names a v ρ := by
  rw [meaning _ rep]
  apply and_congr_left
  intro _
  constructor
  · exact fun h => ⟨_,(Open.exact ..).mp h⟩
  · rintro ⟨s,ty⟩
    have h := (Open.exact ..).mpr ty
    rw [Plan.value h,h]

theorem safe {x : Term n} {Γ ρ σ}
    (ok : (plan x Γ).infer names a base ds v = some out)
    (adm : Center.Admits v out ρ) (rep : Represents names a.vals v ρ)
    (valid : Valid (Γ.read a) σ) : ((plan x Γ).out.read a).OK (x.run σ) :=
  safety (((plan x Γ).meaning rep).mp ((table ok ρ).mp adm)).1 valid

theorem complete (x : Term n) (Γ a base ds v ρ) :
    (∃ out, (plan x Γ).infer unnamed a base ds v = some out ∧ Center.Admits v out ρ) ↔
      (∃ s, x.Typing (Γ.read a) s) ∧ Center.Satisfies v base ρ ∧ Meets ds unnamed a v ρ := by
  rw [principal,typed x Γ (a := a) (unnamed_exact _ _ _)]

theorem rejects (x : Term n) (Γ a base ds v) :
    (plan x Γ).infer unnamed a base ds v = none ↔
    ¬ ∃ ρ, (∃ s, x.Typing (Γ.read a) s) ∧ Center.Satisfies v base ρ ∧ Meets ds unnamed a v ρ := by
  simp only [← typed x Γ (a := a) (unnamed_exact _ _ _),← feasible,← Option.isSome_iff_exists,
    Option.not_isSome_iff_eq_none]

end Plan
end Fresh.Effect.Branch.Open
