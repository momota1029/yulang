import Goal.Intro

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.PaletteWalk

abbrev Pool (α : Type) (n : Nat) := Fin n → List α
abbrev Assignment (α : Type) (n : Nat) := Fin n → α

def permitted {α : Type} {n : Nat} (pool : Pool α n) (answer : Assignment α n) : Prop :=
  ∀ j, answer j ∈ pool j

/-- A short-circuit depth-first walk over the exact product of the
per-slot lists, without materializing the product. -/
def run {α : Type} : (n : Nat) → Pool α n → (Assignment α n → Bool) → Bool
  | 0, _, check => check Fin.elim0
  | n+1, pool, check =>
    (pool 0).any (fun v => run n (fun j => pool j.succ)
      (fun tail => check (Fin.cases v tail)))

theorem exact {α : Type} (n : Nat) (pool : Pool α n) (check : Assignment α n → Bool) :
    run n pool check = true ↔ ∃ answer, permitted pool answer ∧ check answer = true := by
  induction n with
  | zero =>
    constructor
    · intro good
      exact ⟨Fin.elim0,fun i => i.elim0,good⟩
    · rintro ⟨answer,okay,checked⟩
      have same : answer = Fin.elim0 := funext (fun i => i.elim0)
      simpa [run,same] using checked
  | succ n ih =>
    constructor
    · intro good
      obtain ⟨v,member,hit⟩ := List.any_eq_true.mp good
      obtain ⟨tail,policy,verified⟩ := (ih (fun j => pool j.succ) _).mp hit
      refine ⟨Fin.cases v tail,?_,verified⟩
      intro j
      exact Fin.cases (by simpa using member) (fun k => by simpa using policy k) j
    · rintro ⟨answer,policy,verified⟩
      apply List.any_eq_true.mpr
      refine ⟨answer 0,policy 0,?_⟩
      apply (ih (fun j => pool j.succ) _).mpr
      refine ⟨(fun j => answer j.succ),fun j => policy j.succ,?_⟩
      have reconstruct : Fin.cases (answer 0) (fun j => answer j.succ) = answer := by
        funext j
        exact Fin.cases rfl (fun k => rfl) j
      simpa only [reconstruct] using verified

def factorCount {α : Type} : (n : Nat) → Pool α n → Nat
  | 0,_ => 1
  | n+1,pool => (pool 0).length * factorCount n (fun j => pool j.succ)

/-- The guard bounds the number of leaves, not terms' solver depth.
Above it the caller must not interpret false as unsatisfiability. -/
def bounded {α : Type} {n : Nat} (cap : Nat) (pool : Pool α n)
    (check : Assignment α n → Bool) : Bool :=
  factorCount n pool ≤ cap && run n pool check

theorem bounded_exact {α : Type} {n : Nat} (cap : Nat) (pool : Pool α n)
    (check : Assignment α n → Bool) :
    bounded cap pool check = true ↔ factorCount n pool ≤ cap ∧
      ∃ answer, permitted pool answer ∧ check answer = true := by
  simp [bounded,exact]

end Yulang.Goal.PaletteWalk
