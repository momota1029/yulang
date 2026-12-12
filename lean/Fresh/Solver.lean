import Fresh.Decide
import Fresh.Reference

namespace Fresh

/-- For interactive use. Exhausting the pass allowance yields no verdict. -/
def probe (Γ : Env) (e : Raw) : Option Bool :=
  Refine.decideWith Γ e (some 128)

theorem probe_correct {Γ e b} (eq : probe Γ e = some b) :
    b = true ↔ (synth Γ e).Satisfiable := by
  have h := Refine.decideWith_ok Γ e (some 128)
  unfold probe at eq
  rw [eq] at h
  exact h

theorem full_decision (Γ e) :
    ∃ b, Refine.decideWith Γ e none = some b ∧ (b = true ↔ (synth Γ e).Satisfiable) := by
  have h := Refine.decideWith_ok Γ e none
  cases eq : Refine.decideWith Γ e none with
  | none =>
    rw [eq] at h
    exact False.elim (h rfl)
  | some b =>
    rw [eq] at h
    exact ⟨b, rfl, h⟩

def solve (Γ : Env) (e : Raw) : Bool :=
  (Refine.decideWith Γ e none).getD false

theorem solve_exact (Γ e) : solve Γ e = true ↔ (synth Γ e).Satisfiable := by
  obtain ⟨b, eq, h⟩ := full_decision Γ e
  rw [solve, eq]
  exact h

theorem solve_eq_reference (Γ e) : solve Γ e = Reference.solve Γ e :=
  Bool.eq_iff_iff.mpr ((solve_exact Γ e).trans (Reference.solve_exact Γ e).symm)

def inferRaw (Γ : Env) (e : Raw) : Option Scheme :=
  let s := synth Γ e
  if (Refine.checked Γ e s.output.constraints none).getD false then some s else none

theorem inferRaw_eq (Γ e) :
    inferRaw Γ e = (if solve Γ e then some (synth Γ e) else none) := rfl

theorem inferRaw_eq_reference (Γ e) : inferRaw Γ e = Reference.inferRaw Γ e := by
  rw [inferRaw_eq, Reference.inferRaw, solve_eq_reference]

theorem raw_principal (Γ e t) :
    Derives (fun _ => True) Γ e t ↔ ∃ s, inferRaw Γ e = some s ∧ s.Instance t := by
  constructor
  · intro ht
    have yes := (solve_exact Γ e).mpr ((synth_satisfiable Γ e).mpr ⟨t, ht⟩)
    exact ⟨_, by simp [inferRaw_eq, yes], synth_complete ht⟩
  · rintro ⟨s, hs, hi⟩
    rw [inferRaw_eq] at hs
    split at hs
    · cases hs; exact (synth_principal _ _ _).mpr hi
    · contradiction

theorem raw_rejection (Γ e) :
    inferRaw Γ e = none ↔ ¬ ∃ t, Derives (fun _ => True) Γ e t := by
  rw [← synth_satisfiable, ← solve_exact]
  simp [inferRaw_eq]

theorem raw_success {Γ e s} (ok : inferRaw Γ e = some s) :
    s.Satisfiable ∧ ∀ t, s.Instance t ↔ Derives (fun _ => True) Γ e t := by
  rw [inferRaw_eq] at ok
  split at ok
  · rename_i h
    cases ok
    exact ⟨(solve_exact _ _).mp h, fun t => (synth_principal Γ e t).symm⟩
  · contradiction

theorem solve_typable (Γ e) :
    solve Γ e = true ↔ ∃ t, Derives (fun _ => True) Γ e t :=
  (solve_exact Γ e).trans (synth_satisfiable Γ e)

end Fresh
