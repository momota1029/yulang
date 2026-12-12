import Fresh.IntervalRankTwoUse
import Fresh.EffectCorrelation

/-! A reply expression can select the request, a literal, or a local
    alias. Compile the actual lets under the payload and k binders.
    No response type or variable identity is taken from a call site. -/
namespace Fresh.Effect.Echo
open Interval
open Named (Value)
open LetPoly (Context mono)

inductive Pick : Nat → Type where
  | payload : Pick n
  | lit (b : Base) : Pick n
  | var (i : Fin n) : Pick n
  | bind (x : Pick n) (body : Pick (n+1)) : Pick n

namespace Pick

def eval {α : Type} (x : α) (lit : Base → α) {n} : Pick n → (Fin n → α) → α
  | .payload, _ => x
  | .lit b, _ => lit b
  | .var i, env => env i
  | .bind a b, env => eval x lit b (Fin.cases (eval x lit a env) env)

def term {n} : Pick n → LetPoly.Expr
  | .payload => .var (n+1)
  | .lit b => .lit b
  | .var i => .var i.val
  | .bind a b => .bind a.term b.term

/-- none denotes the payload. -/
def origin (p : Pick 0) := p.eval none some Fin.elim0

theorem selection {α : Type} (p : Pick 0) (x : α) (lit : Base → α) :
    p.eval x lit Fin.elim0 = p.origin.elim x lit := by
  have go {n} (a : Pick n) (env : Fin n → Option Base) :
      a.eval x lit (fun i => (env i).elim x lit) = (a.eval none some env).elim x lit := by
    induction a with
    | payload | lit | var => rfl
    | bind a b ha hb =>
      rw [eval,eval,ha,← hb]
      congr 1
      funext i
      cases i using Fin.cases <;> rfl
  have e := go p Fin.elim0
  exact (congrArg (p.eval x lit) (funext fun i => Fin.elim0 i)).trans e

variable {v : Center.Declarations} {n : Nat} {Γ : Context} {x : Value}

def Tracks (v : Center.Declarations) (Γ : Context) (x : Value) (δ : Fin n → Value) :=
  (∀ t, LetPoly.Typing v Γ (.var (n+1)) t ↔ Center.Le v x t) ∧
  ∀ (i : Fin n) t, LetPoly.Typing v Γ (.var i.val) t ↔ Center.Le v (δ i) t

private theorem add {δ : Fin n → Value} (h : Tracks v Γ x δ) {P : Value → Prop} {a}
    (ok : P a) (least : ∀ t, P t → Center.Le v a t) :
    Tracks v (P :: Γ) x (Fin.cases a δ) := by
  have shift (i t) : LetPoly.Typing v (P :: Γ) (.var (i+1)) t ↔ LetPoly.Typing v Γ (.var i) t := by
    simp only [LetPoly.Typing,List.getElem?_cons_succ]
  refine ⟨fun t => (shift _ _).trans (h.1 t),?_⟩
  intro i t
  cases i using Fin.cases with
  | zero =>
    simp only [LetPoly.Typing,Fin.val_zero,List.getElem?_cons_zero,Option.some.injEq]
    constructor
    · rintro ⟨_,u,rfl,m,l⟩
      exact Center.trans (least u m) l
    · exact fun l => ⟨P,a,rfl,ok,l⟩
  | succ i => exact (shift _ _).trans (h.2 i t)

theorem monotone (p : Pick n) {δ η : Fin n → Value}
    (h : ∀ i, Center.Le v (δ i) (η i)) :
    Center.Le v (p.eval x .atom δ) (p.eval x .atom η) := by
  induction p with
  | payload | lit => exact Center.refl _ _
  | var i => exact h i
  | bind a b ha hb =>
    apply hb
    intro i
    cases i using Fin.cases with
    | zero => exact ha h
    | succ i => exact h i

theorem types {δ : Fin n → Value} (h : Tracks v Γ x δ) (p : Pick n) (t) :
    LetPoly.Typing v Γ p.term t ↔ Center.Le v (p.eval x .atom δ) t := by
  induction p generalizing Γ t with
  | payload => exact h.1 t
  | lit => rfl
  | var i => exact h.2 i t
  | bind a b ha hb =>
    rw [term,LetPoly.Typing,eval]
    constructor
    · rintro (⟨ty,init,body⟩ | ⟨_,_,body⟩)
      · have below := (ha h _).mp init
        have high := (hb (add h (P := mono ty) (a := ty) rfl
          (by rintro _ rfl; exact Center.refl _ _)) t).mp body
        refine Center.trans (b.monotone ?_) high
        intro i
        cases i using Fin.cases with
        | zero => exact below
        | succ i => exact Center.refl _ _
      · exact (hb (add h ((ha h _).mpr (Center.refl _ _)) (fun _ => (ha h _).mp)) t).mp body
    · intro l
      exact .inl ⟨_,(ha h _).mpr (Center.refl _ _),(hb (add h (P := mono _) rfl
        (by rintro _ rfl; exact Center.refl _ _)) t).mpr l⟩

end Pick
end Fresh.Effect.Echo
