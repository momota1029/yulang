import Fresh.FieldProjection
import Fresh.RefField
import Fresh.IntervalLetTyping

/-! Closed scalar callbacks passed to known fields. The two uses of
    the receiver's parameter in an identity callback must stay shared.
    Every call contributes constraints before the batch is solved. -/
namespace Fresh.Effect.Branch.FieldScalar
open Interval
variable {n : Nat}

inductive Body where
  | arg
  | int (v : Nat)
  | bit (v : Bool)

def Body.expr : Body → LetPoly.Expr
  | .arg => .var 0
  | .int _ => .lit .int
  | .bit _ => .lit .bool

def Body.arrow (input : Named.Term) : Body → Open.Transfer.Arrow
  | .arg => ⟨input,input⟩
  | .int _ => ⟨.any,.atom .int⟩
  | .bit _ => ⟨.any,.atom .bool⟩

theorem typing (b : Body) (e : Open.Transfer.Arrow) (d ρ) :
    Center.Le d ((b.arrow e.input).value ρ) (e.value ρ) ↔
      LetPoly.Typing d [] (.lam b.expr) (e.value ρ) := by
  cases b <;> simp only [Body.expr,Body.arrow,Open.Transfer.Arrow.value,Named.eval,
    LetPoly.Typing,Center.Le]
  · constructor
    · rintro ⟨_,le⟩
      exact ⟨_,_,⟨_,_,rfl,rfl,Center.refl _ _⟩,Center.refl _ _,le⟩
    · rintro ⟨a,r,⟨p,u,eq,mem,h⟩,lo,hi⟩
      cases eq
      subst_vars
      exact ⟨Center.refl _ _, Center.trans lo (Center.trans h hi)⟩
  all_goals
    constructor
    · rintro ⟨_,le⟩
      exact ⟨.any,_,Center.refl _ _,by simp [Center.Le],le⟩
    · rintro ⟨a,r,h,_,hi⟩
      exact ⟨trivial,Center.trans h hi⟩

structure Site (n : Nat) where
  body : Body
  expected : Open.Transfer.Arrow
  rows : Open.Transfer n

def Site.edges (s : Site n) := (s.body.arrow s.expected.input).edges s.expected

def Site.Accepts (s : Site n) (d ρ) (limit : Events n) :=
  s.rows.Fits [] limit ∧ LetPoly.Typing d [] (.lam s.body.expr) (s.expected.value ρ)

def effects (sites : List (Site n)) := sites.flatMap fun s => s.rows.emits.fixed

theorem site (s : Site n) (d ρ limit) :
    s.rows.emits.fixed ⊆ limit ∧ Center.Satisfies d s.edges ρ ↔ s.Accepts d ρ limit := by
  have h := s.rows.principal (s.body.arrow s.expected.input) s.expected [] limit [] d ρ
  have p : s.rows.project [] = some s.rows.emits.fixed := by
    simp [Open.Transfer.project]
  simp only [p,Option.some.injEq,List.append_nil,typing] at h
  rw [← Center.principal]
  simpa [Site.edges,Site.Accepts,Center.Satisfies] using h

theorem principal (sites : List (Site n)) (base d ρ limit) :
    (effects sites ⊆ limit ∧ ∃ out, Center.infer d (sites.flatMap Site.edges ++ base) = some out ∧
      Center.Admits d out ρ) ↔
    (∀ s ∈ sites, s.Accepts d ρ limit) ∧ Center.Satisfies d base ρ := by
  rw [Center.principal]
  simp only [← site,effects,Center.Satisfies,List.forall_mem_append]
  constructor
  · rintro ⟨row,body,rest⟩
    exact ⟨fun s m => ⟨fun _ h => row (List.mem_flatMap.mpr ⟨s,m,h⟩),
      fun c h => body c (List.mem_flatMap.mpr ⟨s,m,h⟩)⟩,rest⟩
  · rintro ⟨all,rest⟩
    refine ⟨?_,?_,rest⟩
    · intro o h
      obtain ⟨s,m,e⟩ := List.mem_flatMap.mp h
      exact (all s m).1 e
    · intro c h
      obtain ⟨s,m,e⟩ := List.mem_flatMap.mp h
      exact (all s m).2 c e

theorem edge_count (sites : List (Site n)) :
    (sites.flatMap Site.edges).length = 2 * sites.length := by
  induction sites with
  | nil => rfl
  | cons s xs ih =>
    rw [List.flatMap_cons,List.length_append,ih]
    simp [Site.edges,Open.Transfer.Arrow.edges,Nat.mul_add,Nat.add_comm]

def Body.term : Body → Term n
  | .arg => .var 0
  | .int i => .lit (.int i)
  | .bit v => .lit (.bit v)

def Body.eval (x : Value) : Body → Value
  | .arg => x
  | .int i => .int i
  | .bit v => .bit v

theorem inline (b : Body) (x) :
    (b.term (n := n)).run {vars := [x]} = .ret (some (b.eval x)) := by
  cases b <;> rfl

theorem update (b : Body) (o : Mark n) (x) :
    Ref.update o (Ref.make o) (fun v => b.term.run {vars := [v]}) x =
      .ret (some (b.eval x)) := by
  rw [Ref.update_exact,inline]

end Fresh.Effect.Branch.FieldScalar
