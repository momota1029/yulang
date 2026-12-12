import Fresh.EffectLinkRecBody

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Rec
open Yulang Fresh.Interval

open Scc
abbrev Runner := Nat → Data → Outcome Data

/-- This induction invariant ranges over every member of a component.
    Re-entering the component does not decrease its typing height. -/
def Preserves (p : Scc.Program) (run : Runner) :=
  ∀ root n σ, p.Checks root (p.At n) σ → ∀ i, p.Inside root i →
    ∀ v, Has (Named.eval σ (p.arg i)) v → (run i v).Safe (Has (σ i))

theorem Preserves.call {p : Scc.Program} {run root n σ} {c : Scc.Call}
    (ih : Preserves p run) (cov : p.variance = variance)
    (checks : p.Checks root (p.At n) σ) (edge : c ∈ p.calls)
    (src : p.Inside root c.caller) {v} (arg : Has (Named.eval σ c.arg) v) :
    (run c.target v).Safe (Has (Named.eval σ c.out)) := by
  rcases checks.2 _ edge src with ⟨same,le⟩ | ⟨_,t,inst,le⟩
  · simp only [Scc.Program.ty,Scc.Call.ty,Named.eval,Center.Le,cov] at le
    exact (ih _ _ _ checks _ same v (arg.up le.1)).map fun _ h => h.up le.2
  · cases n with
    | zero => contradiction
    | succ k =>
      obtain ⟨dec,τ,_,callee,rfl⟩ := inst
      simp only [Scc.Program.ty,Scc.Call.ty,Named.eval,Center.Le,cov] at le
      exact (ih _ _ _ callee _ ⟨dec,.refl,.refl⟩ v (arg.up le.1)).map fun _ h => h.up le.2

/-- Search the frozen plan by the complete occurrence, including its
    intermediate slot. No runtime type information participates. -/
def lookup (d : Dot) : Scc.Plan → Option Method.Member
  | [] => none
  | (e,m) :: plan =>
    if d.site = e.site ∧ d.arg = e.arg ∧ d.receiver = e.receiver then some m
    else lookup d plan

theorem lookup_hit {d : Dot} {plan : Scc.Plan} (hit : d ∈ plan.map Prod.fst) :
    ∃ m, lookup d plan = some m ∧ (d,m) ∈ plan := by
  induction plan with
  | nil => contradiction
  | cons entry plan ih =>
    obtain ⟨e,m⟩ := entry
    rw [lookup]
    split
    next eq =>
      have same : d = e := by cases d; cases e; simp_all only
      exact ⟨m,rfl,by rw [same]; exact .head _⟩
    next ne =>
      rcases List.mem_cons.mp hit with same | rest
      · subst d; exact False.elim (ne ⟨rfl,rfl,rfl⟩)
      obtain ⟨m,h,mem⟩ := ih rest
      exact ⟨m,h,.tail _ mem⟩

def Action.run (plan : Scc.Plan) (f : Runner) (i : Nat) (t : Named.Term) (v : Data) :
    Action → Outcome Data
  | .ret arg => arg.run v
  | .call j arg => (arg.run v).bind (f j)
  | .dot j key slot arg =>
    match lookup (dotAt i j key slot (arg.term t)) plan with
    | none => .stuck
    | some m => (arg.run v).bind fun w => (f j w).bind (f m.target)

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Rec
