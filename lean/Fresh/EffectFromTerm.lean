import Fresh.EffectFromBuild

/-! Pure scalar expressions. The primitive here is integer addition
    after operator resolution. Variables are lexical names. -/
namespace Fresh.Effect.Branch.Regular.Nested.Args.Source

inductive Term where
  | num (i : Int)
  | bit (b : Bool)
  | var (name : Nat)
  | add (l r : Term)
  | zero (t : Term)
  | bind (name : Nat) (value body : Term)
  deriving Repr

variable {k : Nat}
abbrev Context (k : Nat) := Row (Ref k)
def put (Γ : Context k) (name : Nat) (ty : Ref k) := overlay (single name ty) Γ

namespace Term
open Build

def generate (Γ : Context k) : Term → Build k (Ref k)
  | .num _ => Build.pure int
  | .bit _ => Build.pure bool
  | .var x => read (Γ x)
  | .add a b =>
    Build.bind (a.generate Γ) fun x =>
    Build.bind (b.generate Γ) fun y =>
    Build.bind (emit x int) fun _ =>
    Build.bind (emit y int) fun _ => Build.pure int
  | .zero a =>
    Build.bind (a.generate Γ) fun x =>
    Build.bind (emit x int) fun _ => Build.pure bool
  | .bind x a b => Build.bind (a.generate Γ) fun v => b.generate (put Γ x v)

def Types (le : Order k) (Γ : Context k) : Term → Ref k → Prop
  | .num _, t => t = int
  | .bit _, t => t = bool
  | .var x, t => Γ x = some t
  | .add a b, t => ∃ x, a.Types le Γ x ∧ ∃ y, b.Types le Γ y ∧ le x int ∧ le y int ∧ t = int
  | .zero a, t => ∃ x, a.Types le Γ x ∧ le x int ∧ t = bool
  | .bind x a b, t => ∃ v, a.Types le Γ v ∧ b.Types le (put Γ x v) t

theorem exact (a : Term) (le : Order k) (Γ t) :
    Yields le (a.generate Γ) t ↔ a.Types le Γ t := by
  induction a generalizing Γ t with
  | add a b ia ib =>
    simp only [generate,Types,bind_iff,pure_iff,emit_iff,ia,ib,exists_const]
  | zero a ih => simp [generate,Types,bind_iff,pure_iff,emit_iff,ih]
  | bind x a b ia ib => simp only [generate,Types,bind_iff,ia,ib]
  | _ => simp only [generate,Types,pure_iff,read_iff]

def default? (Γ : Context k) : Option Term → Build k (Option (Ref k))
  | none => Build.pure none
  | some d => Build.bind (d.generate Γ) fun t => Build.pure (some t)

theorem default_exact (le : Order k) (Γ d t) :
    Yields le (default? Γ d) t ↔ Option.Rel (Types le Γ) d t := by
  cases d <;> cases t <;> simp [default?,bind_iff,pure_iff,exact]

end Term
end Fresh.Effect.Branch.Regular.Nested.Args.Source
