import Fresh.EffectSource

/-! Whole-expression guarantee, independent of later type instantiations. -/
namespace Fresh.Effect
variable {a : Shape}

def home (n : Nat) : Place n := fun _ _ => 0

namespace Plan
variable (p : Plan [] a)

def summary : Estimate p.sites a := p.infer id (home _) Facts.empty

def rows : Groups p.sites := p.summary.1

def execute : Run p.sites a := p.lower.run

theorem inferred : Bounds p.summary p.execute := by
  rw [execute,Expr.closed]
  exact p.sound id (home _) (δ := Facts.empty) (by intro _ i; cases i)

theorem concrete :
    p.execute.Fits (denotes p.rows.events) (Models a p.summary.2) :=
  Trace.Fits.mono p.inferred (fun _ m => (Groups.events_exact _ _).mpr m) (fun _ => id)

theorem absent (k : Key) (h : ¬ p.rows.Has (raw k)) (test arm) :
    p.execute.handle (raw k) test .ret arm = p.execute := by
  have no : ∀ o, p.rows.Has o → o ≠ raw k := by
    rintro _ m rfl; exact h m
  exact (Trace.skip p.inferred no test .ret arm).trans (Trace.bind_ret _)

end Plan

namespace Source

theorem inferred (e : Source [] a) : e.Well ↔
    ∃ p, e.lower = some p ∧ p.execute.Fits
      (denotes p.rows.events) (Models a p.summary.2) := by
  rw [← lower_exact,Option.isSome_iff_exists]
  exact ⟨fun ⟨p,h⟩ => ⟨p,h,p.concrete⟩,fun ⟨p,h,_⟩ => ⟨p,h⟩⟩

def check (e : Source [] a) (sig uses v base) :=
  e.lower.bind fun p => Contracts.solve sig uses p.rows.arms v base

theorem check_exact (e : Source [] a) (sig uses v base) :
    (∃ ρ, e.check sig uses v base = some ρ) ↔
      ∃ p, e.lower = some p ∧ ∃ ρ, Interval.Center.Satisfies v base ρ ∧
        Contracts.Fits sig uses p.rows.arms v ρ := by
  unfold check
  cases e.lower <;> simp [Contracts.solve_exact]

theorem checked_execution {e : Source [] a} {sig uses v base ρ}
    (ok : e.check sig uses v base = some ρ) :
    ∃ p, e.lower = some p ∧ Interval.Center.Satisfies v base ρ ∧
      Contracts.Fits sig uses p.rows.arms v ρ ∧
      p.execute.Fits (denotes p.rows.events) (Models a p.summary.2) := by
  obtain ⟨p,h,m⟩ := Option.bind_eq_some_iff.mp ok
  exact ⟨p,h,(Contracts.solve_sound m).1,(Contracts.solve_sound m).2,p.concrete⟩

end Source
end Fresh.Effect
