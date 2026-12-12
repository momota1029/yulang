import Fresh.EffectLinkRecBody

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Rec
open Yulang Fresh.Interval

open Scc
/-! Type checking on pure function bodies with a fixed resolution
    plan. The clause lists and the generated call lists are not inputs. -/
def Arg.Typed (t : Named.Term) (σ : Named.Env) : Arg → Prop
  | .input | .lit _ => True
  | .dec => Center.Le variance (Named.eval σ t) (.atom .int)
  | .pack _ a => a.Typed t σ
  | .unpack k slot => Center.Le variance (Named.eval σ t) (.app k (σ slot))

theorem Arg.exact (a : Arg) (t σ) :
    Center.Satisfies variance (a.bounds t) σ ↔ a.Typed t σ := by
  induction a <;> simp_all only [Center.Satisfies,bounds,List.forall_mem_cons,List.not_mem_nil,
    false_implies,implies_true,Center.Meaning,Named.eval,and_true,Typed]

def Action.Typed (plan : Scc.Plan) (use : Scc.Call → Prop) (i : Nat)
    (t : Named.Term) (σ : Named.Env) : Action → Prop
  | .ret a => a.Typed t σ ∧ Center.Le variance (Named.eval σ (a.term t)) (σ i)
  | .call j a => a.Typed t σ ∧ use ⟨i,j,a.term t,.var i⟩
  | .dot j key slot a =>
    let d := dotAt i j key slot (a.term t)
    a.Typed t σ ∧ (∃ m, (d,m) ∈ plan) ∧ ∀ m, (d,m) ∈ plan →
      use ⟨i,j,a.term t,.var slot⟩ ∧ use ⟨i,m.target,.var slot,.var i⟩

def Body.Typed (plan : Scc.Plan) (use : Scc.Call → Prop) (i : Nat)
    (t : Named.Term) (σ : Named.Env) : Body → Prop
  | .one a => a.Typed plan use i t σ
  | .ifZero yes no => Center.Le variance (Named.eval σ t) (.atom .int) ∧
      yes.Typed plan use i t σ ∧ no.Typed plan use i t σ

theorem Body.exact (b : Body) (plan use i t σ) :
    b.Typed plan use i t σ ↔ Center.Satisfies variance (b.guard t) σ ∧
      ∀ a ∈ b.arms, a.Typed plan use i t σ := by
  cases b <;> simp [Typed,Center.Satisfies,guard,arms,Center.Meaning,Named.eval]

def Body.Local (i : Nat) (t : Named.Term) (σ : Named.Env) (a : Action) :=
  Center.Satisfies variance (a.bounds i t) σ

theorem Action.exact (a : Action) (plan : Scc.Plan) (use i t σ)
    (sites : ∀ d ∈ a.dots i t, ∃ m, (d,m) ∈ plan) :
    a.Typed plan use i t σ ↔
      Body.Local i t σ a ∧
      (∀ c ∈ a.calls i t, use ⟨c.caller,c.target,c.arg,.var c.caller⟩) ∧
      ∀ d ∈ a.dots i t, ∀ m, (d,m) ∈ plan →
        use (Online.producer d) ∧ use (Online.provider (d,m)) := by
  cases a with
  | ret a =>
    simp only [Typed,Body.Local,bounds,Center.Satisfies,List.forall_mem_cons,Center.Meaning,
      Named.eval,calls,dots,List.not_mem_nil,false_implies,implies_true,and_true]
    exact (and_comm).trans (and_congr_right fun _ => (a.exact ..).symm)
  | call j a => simp [Typed,Body.Local,bounds,calls,dots,Arg.exact]
  | dot j key slot a =>
    have selected := sites _ (.head _)
    simp only [Typed,Body.Local,bounds,calls,dots,List.forall_mem_cons,List.not_mem_nil,
      false_implies,implies_true,and_true,true_and,Arg.exact,and_iff_right selected]
    rfl

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Rec
