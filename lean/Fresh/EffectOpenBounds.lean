import Fresh.EffectOpenLimit

/-! A variable can stand for an open row or for a named payload type.
    Naming it is optional. The two primitive eliminations observe
    exactly the upper bounds int and bool, including on unions. -/
namespace Fresh.Effect.Branch.Open
open Interval

abbrev Names := Nat → Option Named.Term
def unnamed : Names := fun _ => none

inductive Kind where
  | integer
  | boolean

def Kind.upper : Kind → Named.Term
  | .integer => .atom .int
  | .boolean => .atom .bool

def Kind.check : Kind → Point → Bool
  | .integer, p => decide (p = .int ())
  | .boolean, p => decide (p ∈ booleans)

/-- A tag fails both primitive observations. Its payload is available
    separately via projection. No nominal variance is assigned to tags. -/
def primitive : Point → Named.Term
  | .int _ => .atom .int
  | .bit _ => .atom .bool
  | .tag _ _ => .any

theorem observed (v ρ k p) :
    Center.Le v (Named.eval ρ (primitive p)) (Named.eval ρ (Kind.upper k)) ↔
      k.check p = true := by
  cases k <;> cases p with
  | bit b => cases b <;> simp [Kind.upper,Kind.check,primitive,Named.eval,Center.Le,booleans]
  | _ => simp [Kind.upper,Kind.check,primitive,Named.eval,Center.Le,booleans]

def Represents (names : Names) (θ : Values) (v ρ) :=
  ∀ i t, names i = some t → ∀ k : Kind,
    Center.Le v (Named.eval ρ t) (Named.eval ρ k.upper) ↔ (θ i).all k.check = true

theorem unnamed_exact (θ v ρ) : Represents unnamed θ v ρ := by
  intro i t h; contradiction

def Ty.lower (names : Names) (θ : Values) : Ty → List Named.Term
  | .var i => match names i with
    | some t => [t]
    | none => (θ i).map primitive
  | .plus l r => l.lower names θ ++ r.lower names θ
  | d => (d.read θ).map primitive

def window (names : Names) (θ : Values) (d : Ty) : Parameter :=
  ⟨d.reduce.lower names θ,[]⟩

theorem lower_exact {names θ v ρ} (ok : Represents names θ v ρ) (k : Kind) (d : Ty) :
    (∀ x ∈ d.lower names θ, Center.Le v (Named.eval ρ x) (Named.eval ρ k.upper)) ↔
      (d.read θ).all k.check = true := by
  induction d with
  | plus l r a b =>
    simp only [Ty.lower,Ty.read,List.forall_mem_append,List.all_append,Bool.and_eq_true,a,b]
  | var i =>
    rw [Ty.lower,Ty.read]
    cases h : names i with
    | none => simp only [List.forall_mem_map,observed,List.all_eq_true]
    | some t => simp only [List.forall_mem_singleton,ok i t h k]
  | _ => simp only [Ty.lower,List.forall_mem_map,observed,List.all_eq_true]

def needs (names θ d) (k : Kind) := Use.generate (window names θ d) (.accept k.upper)

theorem needs_exact {names θ v ρ} (ok : Represents names θ v ρ) (d : Ty) (k) :
    Center.Satisfies v (needs names θ d k) ρ ↔ (d.read θ).all (Kind.check k) = true := by
  rw [needs,Use.generate_exact,Use.Valid,Parameter.receive_upper]
  simp only [window,lower_exact ok,Ty.read_reduce]

theorem joint_window (names θ t i j x y) (l : names i = some x) (r : names j = some y) :
    window names θ ((fields (together t i j)).payload t) = ⟨[x,y],[]⟩ := by
  rw [(together_exact t i j).2.1]
  simp [window,Ty.reduce,Ty.union,Ty.lower,l,r]

end Fresh.Effect.Branch.Open
