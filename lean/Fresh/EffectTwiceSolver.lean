import Fresh.EffectTwiceBatch

/-! The outer handlers check the effects of constructing and using the
    callbacks. Only the arm is checked universally. The callers choose
    their own instances, subject to constraints on the entire batch. -/
namespace Fresh.Effect.Twice
open Interval Payload
variable {a : Shape}

inductive Outer where
  | state
  | echo (key : Key) (arm : Echo.Arm)

namespace Outer

def infer (o : Outer) (e : Source [] a) (i : Inputs) (v : Center.Declarations) :=
  match o with
  | .state => e.inferState i v
  | .echo key arm => e.inferEcho i key arm v

def Typing (o : Outer) (e : Source [] a) (i : Inputs) (v ρ t) :=
  match o with
  | .state => e.StateTyping i v ρ t
  | .echo key arm => e.EchoTyping i key arm v ρ t

theorem principal (o : Outer) (e : Source [] a) (i v ρ t) :
    (∃ ans, o.infer e i v = some ans ∧ ans.Accepts v ρ t) ↔ o.Typing e i v ρ t := by
  cases o with
  | state => exact e.state_principal ..
  | echo => exact e.echo_principal ..

theorem job {o : Outer} {e : Source [] a} {i v ans} (ok : o.infer e i v = some ans) :
    ∃ j : Job a, j.inputs = i ∧ j.infer v = some ans := by
  cases o with
  | state =>
    obtain ⟨j,m,found⟩ := Option.bind_eq_some_iff.mp ok
    exact ⟨j,((e.job_exact ..).mp m).2.1,found⟩
  | echo key arm =>
    obtain ⟨_,j,d,_,found⟩ := (e.echo_found ..).mp ok
    exact ⟨j.listen key,d.2.1,found⟩

end Outer

namespace Batch

def action (b : Batch [] a) (i : Inputs) (h : Arm) :=
  b.source (h.count?.getD 0) (b.start i)

def infer (b : Batch [] a) (i : Inputs) (h : Arm) (o : Outer) (v : Center.Declarations) :=
  if h.count?.isSome then o.infer (b.action i h) (b.config i) v else none

def Typing (b : Batch [] a) (i : Inputs) (h : Arm) (o : Outer) (v ρ t) :=
  (∀ σ, RankTwo.Builds v h.record σ) ∧ o.Typing (b.action i h) (b.config i) v ρ t

theorem found (b : Batch [] a) (i h o v ans) :
    b.infer i h o v = some ans ↔
      h.count?.isSome = true ∧ o.infer (b.action i h) (b.config i) v = some ans := by
  unfold infer
  split <;> simp_all

/-- Pointwise exactness also allows the caller to refine a specific
    instance after inference, for example from a later use of its result. -/
theorem principal (b : Batch [] a) (i h o v ρ t) :
    (∃ ans, b.infer i h o v = some ans ∧ ans.Accepts v ρ t) ↔ b.Typing i h o v ρ t := by
  simp only [found,Typing,← RankTwo.generic_exact,← Arm.count_exact,← Outer.principal]
  constructor
  · rintro ⟨ans,⟨rank,ok⟩,adm⟩
    exact ⟨rank,ans,ok,adm⟩
  · rintro ⟨rank,ans,ok,adm⟩
    exact ⟨ans,⟨rank,ok⟩,adm⟩

variable {b : Batch [] a} {i : Inputs} {h : Arm} {o : Outer} {v : Center.Declarations}
  {ans : Answer a}

theorem witness (ok : b.infer i h o v = some ans) : ∃ ρ, Center.Admits v ans.table ρ := by
  obtain ⟨j,_,m⟩ := Outer.job ((b.found ..).mp ok).2
  exact j.witness m

theorem center_fresh (ok : b.infer i h o v = some ans) {x}
    (mem : x ∈ b.locals i ∨ x ∈ b.names ∨ x ∈ i.reserved) : x < ans.center := by
  obtain ⟨j,inputs,m⟩ := Outer.job ((b.found ..).mp ok).2
  obtain ⟨q,_,prep,_,rfl⟩ := (j.infer_some ..).mp m
  unfold Job.prepare at prep
  split at prep
  · obtain ⟨cs,_,rfl⟩ := Option.map_eq_some_iff.mp prep
    apply StateProblem.fresh
    simp only [StateProblem.names,Job.make,Cell.initialized,Cell.problem,inputs,
      config,List.mem_append,or_assoc]
    rcases mem with m | m | m <;> simp [m]
  · contradiction

/-- At the caller boundary, hide just the generated names. The storage
    type t remains an explicit parameter of both sides. -/
theorem hide (ok : b.infer i h o v = some ans) (ρ : Substitution) (t : Named.Value) :
    (∃ σ, (∀ x, x ∉ b.locals i → x ≠ ans.center → σ x = ρ x) ∧
      σ ans.center = t ∧ Center.Admits v ans.table σ) ↔
    ∃ τ, (∀ x, x ∉ b.locals i → τ x = ρ x) ∧ b.Typing i h o v τ t := by
  constructor
  · rintro ⟨σ,same,atCenter,adm⟩
    let τ := fun x => if x = ans.center then ρ x else σ x
    refine ⟨τ,?_,(b.principal ..).mp ⟨ans,ok,σ,?_,atCenter,adm⟩⟩
    · intro x old
      by_cases eq : x = ans.center <;> simp [τ,eq,same x old]
    · intro x ne
      exact (ite_eq_right ne).symm
  · rintro ⟨τ,old,ty⟩
    obtain ⟨ans',m,σ,same,atCenter,adm⟩ := (b.principal ..).mpr ty
    cases Option.some.inj (m.symm.trans ok)
    exact ⟨σ,fun x nx ne => (same x ne).trans (old x nx),atCenter,adm⟩

theorem rejection (b : Batch [] a) (i h o v) :
    b.infer i h o v = none ↔ ¬ ∃ ρ t, b.Typing i h o v ρ t := by
  constructor
  · rintro no ⟨ρ,t,ty⟩
    obtain ⟨ans,ok,_⟩ := (b.principal ..).mpr ty
    rw [no] at ok
    contradiction
  · intro no
    cases ok : b.infer i h o v with
    | none => rfl
    | some ans =>
      obtain ⟨ρ,adm⟩ := witness ok
      exact False.elim (no ⟨ρ,ρ ans.center,(b.principal ..).mp
        ⟨ans,ok,ρ,fun _ _ => rfl,rfl,adm⟩⟩)

end Batch
end Fresh.Effect.Twice
