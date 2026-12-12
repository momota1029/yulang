import Fresh.EffectLinkOutcome

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Rec
open Yulang Fresh.Interval

/-! A pure recursive fragment with unary covariant constructors.
    Terms refer to the function's parameter, whose type can itself
    be a variable. Projection carries its resolved constructor and
    a center for the payload. -/
open Scc

def variance : Center.Declarations := fun _ => .covariant

inductive Data where
  | scalar (v : Value)
  | pack (key : String) (inner : Data)
  deriving DecidableEq, Repr

def base : Value → Base
  | .num _ => .int
  | .bit _ => .bool

def Data.ty : Data → Named.Value
  | .scalar v => .atom (base v)
  | .pack key d => .app key d.ty

def Has (t : Named.Value) (v : Data) := Center.Le variance v.ty t

theorem Has.up {s t v} (h : Has s v) (le : Center.Le variance s t) : Has t v :=
  Center.trans h le

theorem Has.number {v} (h : Has (.atom .int) v) : ∃ i, v = .scalar (.num i) := by
  cases v with
  | scalar v => cases v <;> simp_all [Has,Data.ty,base,Center.Le]
  | pack => simp [Has,Data.ty,Center.Le] at h

theorem Has.unpack {v k t} (h : Has (.app k t) v) :
    ∃ d, v = .pack k d ∧ Has t d := by
  cases v with
  | scalar => simp [Has,Data.ty,Center.Le] at h
  | pack l d =>
    simp only [Has,Data.ty,Center.Le,variance] at h
    exact ⟨d,by rw [h.1],h.2⟩

inductive Arg where
  | input
  | lit (v : Value)
  | dec
  | pack (key : String) (a : Arg)
  | unpack (key : String) (slot : Nat)

namespace Arg

def term (t : Named.Term) : Arg → Named.Term
  | .input => t
  | .lit v => .atom (base v)
  | .dec => .atom .int
  | .pack k a => .app k (a.term t)
  | .unpack _ slot => .var slot

def bounds (t : Named.Term) : Arg → Center.System
  | .input | .lit _ => []
  | .dec => [.le t (.atom .int)]
  | .pack _ a => a.bounds t
  | .unpack k slot => [.le t (.app k (.var slot))]

def run (v : Data) : Arg → Outcome Data
  | .input => .ok v
  | .lit w => .ok (.scalar w)
  | .dec => match v with
    | .scalar (.num i) => .ok (.scalar (.num (i-1)))
    | _ => .stuck
  | .pack k a => (a.run v).bind fun d => .ok (.pack k d)
  | .unpack k _ => match v with
    | .pack l d => if l = k then .ok d else .stuck
    | _ => .stuck

theorem safe {t σ v} (a : Arg) (arg : Has (Named.eval σ t) v)
    (sat : Center.Satisfies variance (a.bounds t) σ) :
    (a.run v).Safe (Has (Named.eval σ (a.term t))) := by
  induction a with
  | input => exact arg
  | lit => exact Center.refl _ _
  | dec =>
    obtain ⟨i,rfl⟩ := Has.number (arg.up (sat _ (.head _)))
    exact Center.refl _ _
  | pack k a ih =>
    apply Outcome.Safe.bind (ih sat)
    intro d hd
    change Center.Le variance (.app k d.ty) (.app k (Named.eval σ (a.term t)))
    rw [Center.Le]
    exact ⟨rfl,hd⟩
  | unpack k slot =>
    obtain ⟨d,rfl,h⟩ := Has.unpack (k := k) (t := σ slot) (arg.up (sat _ (.head _)))
    rw [run,ite_eq_left rfl]
    exact h

end Arg

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Rec
