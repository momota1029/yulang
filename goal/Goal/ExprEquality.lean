import Goal.Spec

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.ExprEquality

deriving instance DecidableEq for Literal
deriving instance DecidableEq for Pattern

mutual
  /-- Compare full resolved syntax, including every nested arm and authored
  label. An unchanged retry may be omitted only on an exact match. -/
  def same : Expr → Expr → Bool
    | .var i, .var j => i==j
    | .lit x,.lit y => decide (x=y)
    | .lam a,.lam b => same a b
    | .app f a,.app g b => same f g && same a b
    | .letE r b,.letE r' b' => same r r' && same b b'
    | .ctor f k,.ctor g r => f==g && k==r
    | .record r,.record s => sameFields r s
    | .field r l,.field s k => l==k && same r s
    | .caseE r u,.caseE s v => same r s && sameArms u v
    | _,_ => false
  termination_by structural lhs _ => lhs

  def sameFields : List (Nat × Expr) → List (Nat × Expr) → Bool
    | [],[] => true
    | (k,t)::u,(l,s)::v => k==l && same t s && sameFields u v
    | _,_ => false
  termination_by structural lhs _ => lhs

  def sameArms : List (Pattern × Expr) → List (Pattern × Expr) → Bool
    | [],[] => true
    | (p,t)::u,(q,s)::v => decide (p=q) && same t s && sameArms u v
    | _,_ => false
  termination_by structural lhs _ => lhs
end

theorem exact (source : Expr) : ∀ target, same source target = true ↔ source=target := by
  apply Expr.rec (motive_1 := fun e => ∀ f, same e f = true ↔ e=f)
    (motive_2 := fun l => ∀ r, sameFields l r = true ↔ l=r)
    (motive_3 := fun l => ∀ r, sameArms l r = true ↔ l=r)
    (motive_4 := fun p => ∀ f, same p.2 f = true ↔ p.2=f)
    (motive_5 := fun p => ∀ f, same p.2 f = true ↔ p.2=f) (t := source)
  case var => intro index target; cases target <;> simp [same]
  case lit => intro value target; cases target <;> simp [same]
  case lam => intro e ih target; cases target <;> simp [same,ih]
  case app => intro f a hf ha target; cases target <;> simp [same,hf,ha]
  case letE => intro r b hr hb target; cases target <;> simp [same,hr,hb]
  case record => intro fields ih target; cases target <;> simp [same,ih]
  case field => intro r l ih target; cases target <;> simp [same,ih,and_comm]
  case ctor => intro family tag target; cases target <;> simp [same]
  case caseE => intro r arms hR hA target; cases target <;> simp [same,hR,hA]
  case nil => intro target; cases target <;> simp [sameFields]
  case cons =>
    intro a as head tail target
    rcases a with ⟨key,v⟩
    cases target with
    | nil => simp [sameFields]
    | cons b bs =>
      rcases b with ⟨label,w⟩
      simp [sameFields,head,tail,and_assoc]
  case nil => intro target; cases target <;> simp [sameArms]
  case cons =>
    intro a as head tail target
    rcases a with ⟨pat,v⟩
    cases target with
    | nil => simp [sameArms]
    | cons b bs =>
      rcases b with ⟨pattern,w⟩
      simp [sameArms,head,tail,and_assoc]
  case mk => intro _ _ ih; exact ih
  case mk => intro _ _ ih; exact ih

def runChanged {α : Type} (run : Expr → Option α) (earlier next : Expr) : Option α :=
  if same earlier next then none else run next

theorem unchanged_is_skipped {α : Type} (run : Expr → Option α) (term : Expr) :
    runChanged run term term = none := by
  simp [runChanged,(exact term term).mpr rfl]

theorem returned {α : Type} {run : Expr → Option α} {earlier next : Expr} {result : α}
    (actual : runChanged run earlier next = some result) : run next = some result := by
  unfold runChanged at actual
  split at actual
  · contradiction
  · exact actual

theorem possible {α : Type} {run : Expr → Option α} {earlier next : Expr} {result : α}
    (missed : run earlier = none) (known : run next = some result) :
    runChanged run earlier next = some result := by
  unfold runChanged
  split
  · rename_i eqn
    have eq := (exact earlier next).mp eqn
    subst next
    rw [missed] at known
    contradiction
  · exact known

end Yulang.Goal.ExprEquality
