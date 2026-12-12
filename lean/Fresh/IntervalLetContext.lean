import Fresh.IntervalLetUses

/-!
An input interface in nominal syntax. The source side of the
equivalences uses no generated names, normalized bounds or solver.
-/
namespace Fresh.Interval.LetPoly
open Named (Term Value eval)
open Center (Declarations)

inductive Entry where
  | fixed (ty : Term)
  | poly (captured : List Nat) (ty : Term) (bounds : Center.System)
  deriving Repr

def Entry.Types (d : Declarations) (ρ : Named.Env) : Entry → Value → Prop
  | .fixed a, t => t = eval ρ a
  | .poly captured a cs, t =>
    ∃ σ : Named.Env, (∀ i ∈ captured, σ i = ρ i) ∧ Center.Satisfies d cs σ ∧ t = eval σ a

def Entry.emit : Entry → Formula
  | .fixed a => term a
  | .poly captured a cs => signature captured a cs

def context (d : Declarations) (Γ : List Entry) (ρ : Named.Env) := Γ.map (Entry.Types d ρ)

theorem context_exact (d Γ ρ) :
    interpret d (Γ.map Entry.emit) ρ = context d Γ ρ := by
  rw [interpret,context,List.map_map]
  apply List.map_congr_left
  intro entry _
  funext t
  apply propext
  cases entry with
  | fixed => exact term_exact _ _ _ _
  | poly => exact signature_exact _ _ _ _ _ _

theorem source_principal (d Γ e ρ t) :
    (∃ p, infer d (Γ.map Entry.emit) e = some p ∧ Offers p d ρ t) ↔
      Typing d (context d Γ ρ) e t := by
  rw [principal,context_exact]

theorem source_rejection (d Γ e) :
    infer d (Γ.map Entry.emit) e = none ↔ ¬ ∃ ρ t, Typing d (context d Γ ρ) e t := by
  simp only [rejection,context_exact]

theorem source_solve (d Γ e req) :
    (∃ a, solve d (Γ.map Entry.emit) e req = some a) ↔
      ∃ ρ t, Typing d (context d Γ ρ) e t ∧ Center.Satisfies d req (push t ρ) := by
  simp only [solve_exact,Meets,context_exact]

theorem source_let (d Γ e qs) :
    (∃ ρ, checkLet d (Γ.map Entry.emit) e qs = some ρ) ↔
      ∃ ρ, Joint d (context d Γ ρ) e qs ρ := by
  simp only [checkLet_exact,context_exact]

/-- Every instance preserves the input/output relation, including
    when a or b contains a nested invariant argument. -/
theorem identity (d ρ a b) :
    (∃ p, infer d [] (.lam (.var 0)) = some p ∧ Offers p d ρ (.arr a b)) ↔
      Center.Le d a b := by
  rw [principal]
  simp only [Typing,List.getElem?_cons_zero,Option.some.injEq,Center.Le]
  constructor
  · rintro ⟨x,y,⟨_,u,rfl,eq,xy⟩,ax,yb⟩
    subst u
    exact Center.trans ax (Center.trans xy yb)
  · intro h
    exact ⟨a,b,⟨mono a,a,rfl,rfl,h⟩,Center.refl _ _,Center.refl _ _⟩

/-- A type captured by the constant function is determined by ρ,
    independently of the type chosen for the parameter at each use. -/
theorem constant (d ρ x a b) :
    (∃ p, infer d [term x] (.lam (.var 1)) = some p ∧ Offers p d ρ (.arr a b)) ↔
      Center.Le d (eval ρ x) b := by
  rw [principal]
  simp only [Typing,interpret,List.map_cons,List.map_nil,List.getElem?_cons_succ,
    List.getElem?_cons_zero,Option.some.injEq,Center.Le]
  constructor
  · rintro ⟨_,y,⟨_,u,rfl,h,uy⟩,_,yb⟩
    rw [(term_exact _ _ _ _).mp h] at uy
    exact Center.trans uy yb
  · intro h
    exact ⟨a,b,⟨_,_,rfl,(term_exact _ _ _ _).mpr rfl,h⟩,Center.refl _ _,Center.refl _ _⟩

end Fresh.Interval.LetPoly
