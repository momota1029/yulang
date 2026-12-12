import Fresh.IntervalCenter

/-!
The pure nonrecursive fragment. A context entry describes the types
offered by one binding, with no reference to generated slots. The two
let rules are alternatives even for a syntactic value.
-/
namespace Fresh.Interval.LetPoly
open Named (Value)
open Center (Declarations)

inductive Expr where
  | var (i : Nat)
  | lit (b : Base)
  | lam (body : Expr)
  | app (fn arg : Expr)
  | bind (rhs body : Expr)
  deriving Repr

def Expr.isValue : Expr → Bool
  | .var _ | .lit _ | .lam _ => true
  | .app .. | .bind .. => false

abbrev Context := List (Value → Prop)

def mono (a : Value) := fun u : Value => u = a

def Typing (d : Declarations) (Γ : Context) : Expr → Value → Prop
  | .var i, t => ∃ P u, Γ[i]? = some P ∧ P u ∧ Center.Le d u t
  | .lit b, t => Center.Le d (.atom b) t
  | .lam b, t => ∃ a r, Typing d (mono a :: Γ) b r ∧ Center.Le d (.arr a r) t
  | .app f x, t => ∃ a b, Typing d Γ f (.arr a b) ∧ Typing d Γ x a ∧ Center.Le d b t
  | .bind e b, t =>
    (∃ a, Typing d Γ e a ∧ Typing d (mono a :: Γ) b t) ∨
    (e.isValue = true ∧ (∃ a, Typing d Γ e a) ∧ Typing d (Typing d Γ e :: Γ) b t)

def Includes (Γ Δ : Context) :=
  ∀ (i : Nat) (P : Value → Prop), Γ[i]? = some P → ∃ Q : Value → Prop, Δ[i]? = some Q ∧ ∀ t, P t → Q t

variable {Γ Δ : Context} {d : Declarations} {e b : Expr} {t : Value}

private theorem Includes.cons {P Q} (inc : Includes Γ Δ) (h : ∀ t, P t → Q t) :
    Includes (P :: Γ) (Q :: Δ) := by
  intro i p m
  cases i with
  | zero => simp at m; subst p; exact ⟨_,rfl,h⟩
  | succ i => exact inc i p m

theorem weaken (inc : Includes Γ Δ) (ok : Typing d Γ e t) : Typing d Δ e t := by
  induction e generalizing Γ Δ t with
  | var i =>
    obtain ⟨p,u,m,h,l⟩ := ok
    obtain ⟨q,mq,w⟩ := inc i p m
    exact ⟨q,u,mq,w u h,l⟩
  | lit => exact ok
  | lam b ih =>
    obtain ⟨a,r,body,le⟩ := ok
    exact ⟨a,r,ih (inc.cons (fun _ h => h)) body,le⟩
  | app f a hf ha =>
    obtain ⟨x,y,fn,arg,le⟩ := ok
    exact ⟨x,y,hf inc fn,ha inc arg,le⟩
  | bind e b he hb =>
    rw [Typing] at ok ⊢
    rcases ok with ⟨x,h,tb⟩ | ⟨v,⟨x,h⟩,tb⟩
    · exact .inl ⟨x,he inc h,hb (inc.cons (fun _ h => h)) tb⟩
    · exact .inr ⟨v,⟨x,he inc h⟩,hb (inc.cons (fun _ h => he inc h)) tb⟩

/-- In a pure calculus every monomorphic use of a value is already
    admitted by its generalization. The RHS still needs a derivation. -/
theorem value_let (v : e.isValue = true) :
    Typing d Γ (.bind e b) t ↔
      (∃ a, Typing d Γ e a) ∧ Typing d (Typing d Γ e :: Γ) b t := by
  rw [Typing]
  constructor
  · rintro (⟨a,ok,h⟩ | ⟨_,rhs,body⟩)
    · have self : Includes Γ Γ := fun _ p m => ⟨p,m,fun _ hp => hp⟩
      exact ⟨⟨a,ok⟩,weaken (self.cons (fun u eq => (show u = a from eq).symm ▸ ok)) h⟩
    · exact ⟨rhs,body⟩
  · exact fun h => .inr ⟨v,h⟩

theorem computed_let (v : e.isValue = false) :
    Typing d Γ (.bind e b) t ↔ ∃ a, Typing d Γ e a ∧ Typing d (mono a :: Γ) b t := by
  simp [Typing,v]

end Fresh.Interval.LetPoly
