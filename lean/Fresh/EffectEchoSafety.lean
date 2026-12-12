import Fresh.EffectEchoSolver

/-! End-to-end result for the original compiled source, the actual
    rank-two arm, and the state loop. Subtract only visible requests. -/
namespace Fresh.Effect
open Interval Payload

namespace Payload.Job
variable {a : Shape} (j : Job a)

def EchoSafe (key : Key) (arm : Echo.Arm) (ans : Answer a) (v ρ) :=
  let p := j.program.core
  let inner := j.listen key
  let rows := p.rows.subtract (home _) key .total
  Same v ρ a ans.result (inner.runTypes (ground v ρ)).2 ∧
    ∀ encode inject,
      let action := arm.run encode inject (raw key) p.execute
      j.cell.Client rows (home _) j.inputs.unit j.world.ty v ρ (inner.result v ρ) action ∧
      (j.inputs.loop.run (home _) j.inputs.unit action j.inputs.initial).Fits
        (j.cell.remaining rows (home _)).Has
        (fun x => inner.result v ρ x.1 ∧ Center.Le v (j.world.ty x.2) (ρ ans.center))

theorem echo_safe {key arm v ans ρ} (loop : j.inputs.loop.infer = some j.cell)
    (ne : j.DistinctKey key) (valid : Echo.Arm.check arm = true)
    (found : (j.listen key).infer v = some ans) (adm : Center.Admits v ans.table ρ) :
    j.EchoSafe key arm ans v ρ := by
  have ty := (j.listen key).typed found adm
  have fit : j.cell.Fits j.program.core.rows (home _) ans.center v ρ := ty.2.2.2.2
  have cli := (j.listen key).afterRelay ty
  rw [listening ne] at cli
  have trimmed := Echo.trim (p := home _) (key := key)
    (fun e => ne.1 (congrArg Mark.key e)) (fun e => ne.2 (congrArg Mark.key e)) cli
  constructor
  · obtain ⟨_,_,_,_,rfl⟩ := ((j.listen key).infer_some ..).mp found
    exact ((j.listen key).correspondence v ρ).2
  · intro encode inject
    dsimp only
    rw [Echo.Arm.run_exact valid]
    exact ⟨trimmed,StateHandler.preserves loop (Cell.fits_subtract fit key) ty.2.2.2.1 trimmed⟩

end Payload.Job

namespace Source

/-- One inference justifies every instantiation of this same field.
    In particular two projections can use different payloads while
    keeping exactly the same answer and state constraints. -/
theorem echo_instances {a} {e : Source [] a} {i key arm v ans}
    (found : e.inferEcho i key arm v = some ans) (σ : Substitution) (x : Named.Value) :
    RankTwo.Projects [1] σ arm.field (Echo.Arm.signature x (σ 1)) ∧
    LetPoly.Typing v [] arm.field.rhs (Echo.Arm.signature x (σ 1)) :=
  Echo.Arm.project ((echo_found ..).mp found).1 v σ x

theorem echo_safe {a} {e : Source [] a} {i key arm v ans}
    (found : e.inferEcho i key arm v = some ans) :
    ∃ j : Job a, j.inputs = i ∧ e.lower = some j.program.core ∧ i.loop.infer = some j.cell ∧
      ∀ ρ, Center.Admits v ans.table ρ → j.EchoSafe key arm ans v ρ := by
  obtain ⟨valid,j,⟨p,rfl,_,impl⟩,ne,ok⟩ := (echo_found ..).mp found
  have c := (StateHandler.infer_exact ..).mpr impl
  exact ⟨j,rfl,by rw [← analyze_core,p]; rfl,c,fun _ => j.echo_safe c ne valid ok⟩

theorem echo_result {e : Source [] .atom} {i key arm v ans}
    (found : e.inferEcho i key arm v = some ans) :
    ∃ p c, e.lower = some p ∧ i.loop.infer = some c ∧
    ∀ ρ, Center.Admits v ans.table ρ → ∀ encode,
      let action := arm.run encode id (raw key) p.execute
      let rows := p.rows.subtract (home _) key .total
      (i.loop.run (home _) i.unit action i.initial).Fits
        (c.remaining rows (home _)).Has
        (fun x => possibilities v ρ ans.result (token i.kind i.unit x.1) ∧
          Center.Le v (token i.kind i.unit x.2) (ρ ans.center)) := by
  obtain ⟨j,rfl,lower,loop,all⟩ := echo_safe found
  refine ⟨_,_,lower,loop,?_⟩
  intro ρ adm encode
  obtain ⟨eq,run⟩ := all ρ adm
  exact (run encode id).2.mono (fun _ => id) (fun x m => ⟨(eq _).mpr m.1,m.2⟩)

end Source
end Fresh.Effect
