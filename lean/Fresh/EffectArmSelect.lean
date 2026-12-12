import Fresh.EffectArmExpr

/-! Both constructs use the same binding, guard and body rules.
    A failed guard continues at the next arm, including after the
    left side of an or-pattern has committed to its binding. -/
namespace Fresh.Effect.Branch
variable {n : Nat}

structure Arm (n : Nat) where
  pat : Pat
  body : Code n
  guard : Option (Code n) := none

namespace Arm
variable (a : Arm n)

def test := a.guard.getD (.lit (.bit true))

def run (σ : Store n) (x : Value) (next : Run n) : Run n :=
  match a.pat.pick x with
  | none => next
  | some y =>
    (a.test.run (σ.put y)).bind fun b => match b with
      | some (.bit true) => a.body.run (σ.put y)
      | some (.bit false) => next
      | _ => .ret none

def context (Γ : Ctx n) (d : Domain) := Γ.put (a.pat.bindings d)

def infer (Γ : Ctx n) (d : Domain) :=
  let ctx := a.context Γ d
  (a.test.infer ctx).bind fun g =>
    if g.vals.all (fun p => decide (p ∈ booleans))
    then (a.body.infer ctx).map g.keep
    else none

def Typing (Γ : Ctx n) (d : Domain) (s : Summary n) :=
  let ctx := a.context Γ d
  ∃ g b, a.test.Typing ctx g ∧ (∀ p ∈ g.vals, p ∈ booleans) ∧
    a.body.Typing ctx b ∧ g.keep b = s

theorem exact (Γ d s) : a.infer Γ d = some s ↔ a.Typing Γ d s := by
  simp only [infer,Typing,Option.bind_eq_some_iff,a.test.exact,List.all_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨g,ty,h⟩
    split at h
    · obtain ⟨b,m,rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨g,b,ty,by assumption,(a.body.exact ..).mp m,rfl⟩
    · contradiction
  · rintro ⟨g,b,ty,good,h,rfl⟩
    refine ⟨g,ty,?_⟩
    rw [ite_eq_left good]
    exact Option.map_eq_some_iff.mpr ⟨b,(a.body.exact ..).mpr h,rfl⟩

def Miss (x : Value) := a.guard.isSome = true ∨ a.pat.pick x = none

theorem safe {Γ σ d x s r} {next : Run n} (ty : a.Typing Γ d s)
    (valid : Valid Γ σ) (m : point x ∈ d) (tail : a.Miss x → Summary.OK r next) :
    (s.merge r).OK (a.run σ x next) := by
  obtain ⟨g,b,gt,only,bt,rfl⟩ := ty
  rw [run]
  split
  · exact (tail (.inr (by assumption))).right _
  · rename_i y eq
    have env : Valid (a.context Γ d) (σ.put y) := valid.put (Pat.binding m eq)
    have body := a.body.safe bt env
    cases h : a.guard with
    | none =>
      simp only [test,h,Option.getD_none,Code.lit,Trace.bind]
      exact (body.after g).left r
    | some check =>
      have nx := tail (.inl (by rw [h]; rfl))
      rw [show (g.keep b).merge r = g.keep (b.merge r) by
        simp [Summary.keep,Summary.merge,List.append_assoc]]
      apply (a.test.safe gt env).seq
      intro u mem
      have bit := only _ mem
      cases u with
      | bit val => cases val; exact nx.right _; exact body.left _
      | _ => simp [point,booleans] at bit

end Arm
end Fresh.Effect.Branch
