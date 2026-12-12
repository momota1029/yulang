import Fresh.IntervalComponents

/-!
A finite derivation uses one assignment for an entire recursive
component. A call leaving the component gets its own subderivation.
Height counts only crossings. No height is supplied to inference.
-/
namespace Fresh.Interval.Scc
open Named (Value eval)

abbrev Context := Nat → Named.Env → Value → Prop

namespace Program

def Accepts (p : Program) (i : Nat) (Γ : Context) (σ : Named.Env) (c : Call) :=
  (p.Inside i c.target ∧ Center.Le p.variance (eval σ (p.ty c.target)) (eval σ c.ty)) ∨
  (¬ p.Inside i c.target ∧ ∃ t, Γ c.target σ t ∧ Center.Le p.variance t (eval σ c.ty))

def Checks (p : Program) (i : Nat) (Γ : Context) (σ : Named.Env) :=
  (∀ j, p.Inside i j → Center.Satisfies p.variance (p.bounds j) σ) ∧
  ∀ c ∈ p.calls, p.Inside i c.caller → p.Accepts i Γ σ c

def At (p : Program) : Nat → Context
  | 0 => fun _ _ _ => False
  | n+1 => fun i ρ t => i ∈ p.names ∧ ∃ σ : Named.Env,
      (∀ k ∈ p.captured, σ k = ρ k) ∧ p.Checks i (p.At n) σ ∧ t = eval σ (p.ty i)

def Instance (p : Program) : Context := fun i ρ t => ∃ n, p.At n i ρ t

def Valid (p : Program) (ρ : Named.Env) :=
  p.Closed ∧ ∀ i ∈ p.names, ∃ t, p.Instance i ρ t

variable {p : Program} {n m i : Nat} {ρ τ : Named.Env} {t : Value}

theorem declared (h : p.Instance i ρ t) : i ∈ p.names := by
  obtain ⟨_|n,h⟩ := h
  · contradiction
  · exact h.1

theorem captured_eq (agree : ∀ k ∈ p.captured, ρ k = τ k) :
    p.Instance i ρ t ↔ p.Instance i τ t := by
  apply exists_congr
  intro n
  cases n with
  | zero => rfl
  | succ n =>
    simp only [At]
    apply and_congr_right
    intro _
    apply exists_congr
    intro σ
    exact and_congr_left' (forall_congr' fun k => forall_congr' fun m => by rw [agree k m])

theorem higher (h : p.At n i ρ t) (le : n ≤ m) : p.At m i ρ t := by
  induction n generalizing i ρ t m with
  | zero => contradiction
  | succ n ih =>
    cases m with
    | zero => exact False.elim (Nat.not_succ_le_zero _ le)
    | succ m =>
      obtain ⟨dec,σ,cap,⟨bs,cs⟩,eq⟩ := h
      refine ⟨dec,σ,cap,⟨bs,?_⟩,eq⟩
      intro c e src
      rcases cs c e src with int | ⟨ext,u,sub,ty⟩
      · exact .inl int
      · exact .inr ⟨ext,u,ih sub (Nat.le_of_succ_le_succ le),ty⟩

end Program
end Fresh.Interval.Scc
