import Fresh.EffectLinkRecEval
import Fresh.EffectLinkExecution

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Rec
open Yulang Fresh.Interval

open Scc

theorem entering {s : Scalar} {ρ : Named.Env} {v} (h : s.Accepts v) :
    Has (Named.eval ρ s.term) (.scalar v) := by
  cases s <;> cases v <;> first | contradiction | exact Center.refl _ _

def extract : Data → Outcome Value
  | .scalar w => .ok w
  | .pack _ _ => .stuck

theorem leaving {s : Scalar} {ρ : Named.Env} {v} (h : Has (Named.eval ρ s.term) v) :
    (extract v).Safe s.Accepts := by
  cases v with
  | scalar w =>
    cases s <;> cases w <;> simp_all [Scalar.term,Has,Data.ty,base,Center.Le,Named.eval,
      extract,Outcome.Safe,Scalar.Accepts]
  | pack k d => cases s <;> simp [Scalar.term,Has,Data.ty,Center.Le,Named.eval] at h

namespace Definitions
variable (ds : Definitions)

def implementation (plan : Scc.Plan) (depth : Nat) (i : Nat) (w : Value) : Outcome Value :=
  (ds.eval plan depth i (.scalar w)).bind extract

theorem implements {plan} (resolved : Online.Resolves ds.group [] ds.group.dots plan)
    (depth ρ) : Implements (ds.group.program plan) ρ (ds.implementation plan depth) := by
  intro i sig adm w input
  obtain ⟨t,⟨_|n,h⟩,le⟩ := adm
  · contradiction
  obtain ⟨dec,σ,_,checks,rfl⟩ := h
  simp only [Scc.Program.ty,Signature.ty,Named.eval,Center.Le] at le
  have v := (entering (ρ := ρ) input).up le.1
  have result := ds.preserves resolved depth i n σ checks i ⟨dec,.refl,.refl⟩ _ v
  exact Outcome.Safe.bind result fun _ member => leaving (member.up le.2)

def link (fs : Functions) (b : Uses fs) (captured : Store := empty) : Block :=
  ⟨ds.group,fs,b,captured⟩

theorem respects {plan} (resolved : Online.Resolves ds.group [] ds.group.dots plan)
    (depth ρ fs b captured) :
    (ds.link fs b captured).Respects ρ (ds.implementation plan depth) := by
  intro other res _
  rw [resolved.unique res]
  exact ds.implements res depth ρ

end Definitions

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Rec
