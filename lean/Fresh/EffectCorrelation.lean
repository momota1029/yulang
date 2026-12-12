import Fresh.EffectShared

/-! Comparison only. The correlated rule is not used by the checker.
    Here the same parameter appears in payload and response (echo).
    A relation allows no resumption or several different resumptions. -/
namespace Fresh.Effect.Comparison
open Interval
open Named (Term Value eval)

abbrev Reply := Value → Value → Prop

def Uniform (v : Center.Declarations) (ρ : Substitution) (ts : List Term) (r : Reply) :=
  ∀ x, (Parameter.mk ts ts).Receives v ρ x →
    ∀ y, r x y → (Parameter.mk ts ts).Resumes v ρ y

def Correlated (v : Center.Declarations) (ρ : Substitution) (ts : List Term) (r : Reply) :=
  ∀ t ∈ ts, ∀ x, Center.Le v x (eval ρ t) → ∀ y, r x y → Center.Le v y (eval ρ t)

theorem safe {v ρ ts r} (ok : Uniform v ρ ts r) : Correlated v ρ ts r :=
  fun t m x h y reply => ok x ⟨t,m,h⟩ y reply t m

/-- If replies do not depend on the particular payload, the more
    permissive rule gives exactly the same intersection obligation. -/
theorem independent (v ρ ts) (sends : Value → Prop) :
    Correlated v ρ ts (fun _ => sends) ↔
      ∀ y, sends y → (Parameter.mk [] ts).Resumes v ρ y := by
  constructor
  · exact fun h y hy t m => h t m _ (Center.refl _ _) y hy
  · exact fun h t m _ _ y hy => h y hy t m

theorem echo (v ρ ts) : Correlated v ρ ts Eq :=
  fun _ _ _ h _ e => e ▸ h

theorem strict (v ρ) :
    Correlated v ρ [.atom .int,.atom .str] Eq ∧
    ¬ Uniform v ρ [.atom .int,.atom .str] Eq := by
  refine ⟨echo _ _ _,fun h => ?_⟩
  have bad := h (.atom .int) ⟨.atom .int,by simp,Center.refl _ _⟩ _ rfl (.atom .str) (by simp)
  simp [eval,Center.Le] at bad

theorem no_mixed_store (v ρ) :
    ¬ (Parameter.mk [.atom .int,.atom .str] [.atom .int,.atom .str]).Forward v ρ := by
  intro h
  exact (strict v ρ).2 (fun x input y eq => eq ▸ h x input)

end Fresh.Effect.Comparison
