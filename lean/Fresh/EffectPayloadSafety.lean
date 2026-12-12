import Fresh.EffectPayloadSolver

/-! Whole-expression correctness. Client is a conclusion for every
    substitution admitted by the table. There is no typing premise on
    the source's payloads, functions, or continuations. -/
namespace Fresh.Effect
open Interval
open Payload
variable {a : Shape}

namespace Payload.Job
variable (j : Job a)

def result (v ρ) :=
  Live j.world v ρ a (j.runTypes (ground v ρ)).2 j.program.core.summary.2

theorem afterRelay {v ρ t} (typed : j.Typing v ρ t) :
    j.cell.Client j.program.core.rows (home _) j.inputs.unit j.world.ty v ρ
      (j.result v ρ) (Echo.relay j.world.target j.program.core.execute) := by
  rw [Plan.execute,Expr.closed]
  exact j.program.safe j.world id (home _) (by intro _ i; cases i) typed.2.1

theorem client {v ρ t} (plain : j.echo = none) (typed : j.Typing v ρ t) :
    j.cell.Client j.program.core.rows (home _) j.inputs.unit j.world.ty v ρ
      (j.result v ρ) j.program.core.execute := by
  have eq : j.world.target = none := by simp [World.target,world,plain]
  have c := j.afterRelay typed
  rw [eq] at c
  exact c

theorem typed {v ans ρ} (found : j.infer v = some ans) (adm : Center.Admits v ans.table ρ) :
    j.Typing v ρ (ρ ans.center) :=
  (j.principal ..).mp ⟨ans,found,ρ,fun _ _ => rfl,rfl,adm⟩

/-- All residual continuations satisfy the same result and storage
    conditions, including after external multi-shot resumption. -/
def Safe (ans : Answer a) (v ρ) :=
  let p := j.program.core
  Same v ρ a ans.result (j.runTypes (ground v ρ)).2 ∧
  j.cell.Client p.rows (home _) j.inputs.unit j.world.ty v ρ (j.result v ρ) p.execute ∧
  (j.inputs.loop.run (home _) j.inputs.unit p.execute j.inputs.initial).Fits
    (j.cell.remaining p.rows (home _)).Has
    (fun x => j.result v ρ x.1 ∧ Center.Le v (j.world.ty x.2) (ρ ans.center))

theorem safe {v ans ρ} (plain : j.echo = none) (loop : j.inputs.loop.infer = some j.cell)
    (found : j.infer v = some ans) (adm : Center.Admits v ans.table ρ) : j.Safe ans v ρ := by
  have ty := j.typed found adm
  have cli := j.client plain ty
  have fit : j.cell.Fits j.program.core.rows (home _) ans.center v ρ := ty.2.2.2.2
  refine ⟨?_,cli,StateHandler.preserves loop fit ty.2.2.2.1 cli⟩
  obtain ⟨_,_,_,_,rfl⟩ := (j.infer_some ..).mp found
  exact (j.correspondence v ρ).2

end Payload.Job

namespace Source

def job (e : Source [] a) (i : Inputs) : Option (Job a) :=
  e.analyze.bind fun p => i.loop.infer.bind fun c =>
    if idx : c.index = 0 then some ⟨p,c,idx,i,none⟩ else none

def inferState (e : Source [] a) (i : Inputs) (v : Center.Declarations) :=
  (e.job i).bind fun j => j.infer v

def Describes (e : Source [] a) (i : Inputs) (j : Job a) :=
  e.analyze = some j.program ∧ j.inputs = i ∧ j.echo = none ∧
  (StateHandler.Implements i.loop.first i.loop.second j.cell ∨
    StateHandler.Implements i.loop.second i.loop.first j.cell)

theorem job_exact (e : Source [] a) (i j) : e.job i = some j ↔ e.Describes i j := by
  unfold job Describes
  rw [Option.bind_eq_some_iff,← StateHandler.infer_exact]
  constructor
  · rintro ⟨p,h,rest⟩
    obtain ⟨c,loop,eq⟩ := Option.bind_eq_some_iff.mp rest
    split at eq
    · cases eq
      exact ⟨h,rfl,rfl,loop⟩
    · contradiction
  · cases j with
    | mk p c idx inputs echo =>
      rintro ⟨h,rfl,rfl,loop⟩
      exact ⟨p,h,Option.bind_eq_some_iff.mpr ⟨c,loop,by rw [dite_eq_left idx]⟩⟩

def StateTyping (e : Source [] a) (i : Inputs) (v ρ t) :=
  ∃ j, e.Describes i j ∧ j.Typing v ρ t

theorem state_principal (e : Source [] a) (i v ρ t) :
    (∃ ans, e.inferState i v = some ans ∧ ans.Accepts v ρ t) ↔ e.StateTyping i v ρ t := by
  simp only [inferState,Option.bind_eq_some_iff,StateTyping,← job_exact,← Job.principal]
  constructor
  · rintro ⟨ans,⟨j,h,ok⟩,adm⟩
    exact ⟨j,h,ans,ok,adm⟩
  · rintro ⟨j,h,ans,ok,adm⟩
    exact ⟨ans,⟨j,h,ok⟩,adm⟩

theorem state_witness {e : Source [] a} {i v ans} (h : e.inferState i v = some ans) :
    ∃ ρ, Center.Admits v ans.table ρ := by
  obtain ⟨j,_,ok⟩ := Option.bind_eq_some_iff.mp h
  exact j.witness ok

theorem state_rejection (e : Source [] a) (i v) :
    e.inferState i v = none ↔ ¬ ∃ ρ t, e.StateTyping i v ρ t := by
  constructor
  · rintro no ⟨ρ,t,ty⟩
    obtain ⟨ans,h,_⟩ := (e.state_principal ..).mpr ty
    rw [no] at h
    contradiction
  · intro no
    cases ok : e.inferState i v with
    | none => rfl
    | some ans =>
      obtain ⟨ρ,adm⟩ := state_witness ok
      exact False.elim (no ⟨ρ,ρ ans.center,(e.state_principal ..).mp
        ⟨ans,ok,ρ,fun _ _ => rfl,rfl,adm⟩⟩)

theorem state_safe {e : Source [] a} {i v ans} (h : e.inferState i v = some ans) :
    ∃ j : Job a, j.inputs = i ∧ e.lower = some j.program.core ∧ i.loop.infer = some j.cell ∧
      ∀ ρ, Center.Admits v ans.table ρ → j.Safe ans v ρ := by
  obtain ⟨j,hj,ok⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p,rfl,plain,loop⟩ := (e.job_exact ..).mp hj
  have c := (StateHandler.infer_exact ..).mpr loop
  exact ⟨j,rfl,by rw [← analyze_core,p]; rfl,c,fun _ => j.safe plain c ok⟩

/-- At an atomic result the symbolic union directly bounds the
    returned token, without exposing an abstract value transformer. -/
theorem state_result {e : Source [] .atom} {i v ans} (h : e.inferState i v = some ans) :
    ∃ p c, e.lower = some p ∧ i.loop.infer = some c ∧
    ∀ ρ, Center.Admits v ans.table ρ →
      (i.loop.run (home _) i.unit p.execute i.initial).Fits
        (c.remaining p.rows (home _)).Has
        (fun x => possibilities v ρ ans.result (token i.kind i.unit x.1) ∧
          Center.Le v (token i.kind i.unit x.2) (ρ ans.center)) := by
  obtain ⟨j,rfl,lower,loop,all⟩ := state_safe h
  refine ⟨_,_,lower,loop,?_⟩
  intro ρ adm
  obtain ⟨eq,_,fit⟩ := all ρ adm
  exact fit.mono (fun _ => id) (fun x m => ⟨(eq _).mpr m.1,m.2⟩)

end Source
end Fresh.Effect
