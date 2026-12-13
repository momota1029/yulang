import Fresh.EffectMethodExact
import Fresh.EffectStackRun

/-! Infer the value domain and marked row of the same computation before
    selecting a unary act method. Each method body installs one shallow
    handler. The next dot sees the residual row, including effects of the
    arms and unprotected resumption. All sites are at the root zone. -/
namespace Fresh.Effect.Branch.Method
open Yulang.Methods
variable {n : Nat}

structure Body (n : Nat) where
  permission : Permission
  operations : OpArms n
  values : ValueArms n := .nil

def Body.wrap (h : Body n) (x : Term n) :=
  Term.handle x root h.permission h.operations h.values

def Body.rules (h : Body n) := handler root h.permission h.operations.compile h.values.compile

/-- Higher-priority hits cause this act-only lowering to fail. Never
    silently select an act on a failed value or role application. -/
structure Scope (n : Nat) where
  name : Nat
  direct : Point → Nat → List Dot.Direct
  roles : Yulang.MethodResolution.Scope
  methods : Nat → Nat → Option Nat
  bodies : Nat → Option (Body n)

def Scope.site (c : Scope n) (d : Domain) : Dot.Site :=
  ⟨c.name,if d.isEmpty then none else some (d.flatMap fun p => c.direct p c.name),
    c.roles,c.methods⟩

def Scope.resolve (c : Scope n) (s : Summary n) :=
  (c.site s.vals).resolve (Block.visible s.row)

def Scope.select (c : Scope n) (s : Summary n) : Option (Body n) :=
  match c.resolve s with
  | .unique (.effect _ d) => c.bodies d
  | _ => none

def Scope.Selects (c : Scope n) (s : Summary n) (h : Body n) :=
  ∃ p d, (c.site s.vals).Answers (fun j => ∃ k, raw k ∈ s.row ∧ k.parent = j)
    (.unique (.effect p d)) ∧ c.bodies d = some h

theorem Scope.select_exact (c : Scope n) (s h) : c.select s = some h ↔ c.Selects s h := by
  simp only [Selects,← Dot.Site.resolve_exact _ _ (Block.visible_exact s.row)]
  unfold select resolve
  cases (c.site s.vals).resolve (Block.visible s.row) with
  | unique t => cases t <;> simp [and_assoc]
  | _ => simp

inductive Step (n : Nat) where
  | explicit (h : Body n)
  | dot (c : Scope n)

def Step.choose (s : Summary n) : Step n → Option (Body n)
  | .explicit h => some h
  | .dot c => c.select s

def Step.Matches (s : Summary n) : Step n → Body n → Prop
  | .explicit f,h => f = h
  | .dot c,h => c.Selects s h

theorem Step.exact (s : Summary n) (k h) : choose s k = some h ↔ Matches s k h := by
  cases k <;> simp [choose,Matches,Scope.select_exact]

inductive Source (n : Nat) where
  | action (x : Term n)
  | apply (x : Source n) (step : Step n)

structure Plan (n : Nat) where
  expanded : Term n
  summary : Summary n

def Source.lower : Source n → Option (Plan n)
  | .action x => (x.infer {}).map (Plan.mk x)
  | .apply x step => do
    let p ← x.lower
    let h ← step.choose p.summary
    let s ← h.rules.infer {} p.summary
    return ⟨h.wrap p.expanded,s⟩

def Source.Typing : Source n → Plan n → Prop
  | .action x,p => p.expanded = x ∧ x.Typing {} p.summary
  | .apply x step,p => ∃ q h, x.Typing q ∧ step.Matches q.summary h ∧
      h.rules.Typing {} q.summary p.summary ∧ p.expanded = h.wrap q.expanded

theorem Source.exact (x : Source n) (p) : x.lower = some p ↔ x.Typing p := by
  induction x generalizing p with
  | action x =>
    cases p
    simp [lower,Typing,← Term.exact,Option.map_eq_some_iff,eq_comm]
    exact and_comm
  | apply x k ih =>
    simp only [lower,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,
      Option.some.injEq,ih,Step.exact,Handler.exact,Typing]
    constructor
    · rintro ⟨q,ty,h,hit,s,ok,rfl⟩
      exact ⟨q,h,ty,hit,ok,rfl⟩
    · rintro ⟨q,h,ty,hit,ok,eq⟩
      exact ⟨q,ty,h,hit,_,ok,by rw [← eq]⟩

theorem Source.expansion {x : Source n} {p} (ok : x.Typing p) :
    p.expanded.Typing {} p.summary := by
  induction x generalizing p with
  | action x => rw [ok.1]; exact ok.2
  | apply x k ih =>
    obtain ⟨q,h,ty,_,rules,eq⟩ := ok
    rw [eq]
    exact ⟨_,ih ty,rules⟩

theorem Source.explicit_call {x : Source n} {p} (ok : x.lower = some p)
    {c : Scope n} {h} (hit : c.Selects p.summary h) :
    (x.apply (.dot c)).lower = (x.apply (.explicit h)).lower := by
  simp only [lower,ok,Option.bind_eq_bind,Option.bind_some,Step.choose,
    (c.select_exact ..).mpr hit]

end Fresh.Effect.Branch.Method
