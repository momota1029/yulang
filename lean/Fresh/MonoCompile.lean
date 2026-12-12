import Fresh.MonoOutput
import Fresh.MonoSearch
import Fresh.MonoCostSize

namespace Fresh.Mono
open Fresh.Effect.Branch.Regular.Nested.Args.Source
open Link Link.Rec Interval

open Effect.Branch.Regular.Nested Joint

/-- Only the first valid witness is needed for code generation. -/
def compile (e : Rec.Module) := e.block.firstResult.bind (generate e)

def compileChecked (e : Rec.Module) (cs : List Catcher) (mask : Effect.Permission) :=
  if permits cs && conforms e.body.ops cs mask then compile e else none

variable {e : Rec.Module} {p : Program} {r : Result e.block.size}

theorem emitted (out : compile e = some p) :
    ∃ a ∈ e.infer, generate e a = some p := by
  obtain ⟨a,h,g⟩ := Option.bind_eq_some_iff.mp out
  rw [Rec.Module.infer,e.block.pruned_eq]
  exact ⟨a,e.block.firstResult_mem h,g⟩

theorem compiled (e : Rec.Module) :
    (∃ p, compile e = some p) ↔ e.block.HasSolution := by
  rw [← e.block.feasible]
  constructor
  · rintro ⟨p,out⟩
    obtain ⟨a,h,_⟩ := emitted out
    rw [Rec.Module.infer,e.block.pruned_eq] at h
    exact ⟨a,h⟩
  · intro sol
    cases h : e.block.firstResult with
    | none => exact False.elim ((e.block.firstResult_none.mp h) (e.block.feasible.mp sol))
    | some a =>
      rw [compile,h,Option.bind_some]
      exact generated (e := e) (e.block.firstResult_mem h)

theorem compile_none (e : Rec.Module) :
    compile e = none ↔ ¬ ∃ (ρ : Named.Env) (T : Type) (m : Effect.Branch.Regular.Nested.Graph 0 T) (v : Ref e.block.size → T),
      ∃ z n row, e.Typed ρ z n m v row := by
  rw [← e.rejected,e.failed,← compiled]
  cases compile e <;> simp

/-- The first witness suffices even if another witness was used to
    establish the desired result type and residual effects. -/
theorem correct (out : compile e = some p) (mem : r ∈ e.infer) (depth) :
    p.run depth = e.run r depth := by
  obtain ⟨a,h,g⟩ := emitted out
  exact (execution h g depth).trans (e.same_run h mem depth)

theorem bounds (out : compile e = some p) (H : Nat) (names : ∀ i ∈ e.defs.names, Index.height i ≤ H) :
    instructions p.code ≤ 2 * e.defs.names.length ∧
    p.code.nodes ≤ (e.defs.names.map Index.height).sum ∧
    ∃ a ∈ e.infer, (assembleMetered e.defs a.group.plan).1 = p.code ∧
      (assembleMetered e.defs a.group.plan).2 ≤ 7 * e.defs.names.length * H := by
  obtain ⟨a,h,g⟩ := emitted out
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp g
  have hit := h
  rw [Rec.Module.infer,e.block.pruned_eq] at hit
  have size := code_size e.defs a.group.plan
  exact ⟨size.1,size.2,a,h,assembleMetered_fst ..,
    work_resolved_uniform (ds := e.defs) (Link.Block.resolved hit) H names⟩

theorem accepted (e : Rec.Module) (cs mask) :
    (∃ p, compileChecked e cs mask = some p) ↔ ∃ a, a ∈ e.check cs mask := by
  rw [Rec.Module.check,e.block.accepted,← compiled,← permits_exact,← conforms_exact,
    ← Bool.and_eq_true,compileChecked]
  change _ ↔ _ ∧ (permits cs && conforms e.body.ops cs mask) = true
  split <;> simp_all

variable {cs : List Catcher} {mask : Effect.Permission}

theorem checked_correct (out : compileChecked e cs mask = some p)
    (mem : r ∈ e.check cs mask) (depth) : p.run depth = e.run r depth := by
  obtain ⟨_,_,a,h,rfl⟩ := (e.block.checked ..).mp mem
  rw [compileChecked] at out
  split at out
  · exact correct out (r := a) (by rwa [Rec.Module.infer,e.block.pruned_eq]) depth
  · contradiction

theorem compiled_safe (out : compileChecked e cs mask = some p)
    (mem : r ∈ e.check cs mask) (depth) :
    Bounded r.report.ops (Post r.report.Supports) (handleAll (p.run depth) (cs.map Catcher.arm)) := by
  rw [checked_correct out mem]
  exact e.checked_safe mem depth

theorem compiled_closed (out : compileChecked e cs (.only []) = some p)
    (mem : r ∈ e.check cs (.only [])) (depth) :
    ∃ v, handleAll (p.run depth) (cs.map Catcher.arm) = .done v ∧ Post r.report.Supports v ∧
      ∀ {n : Nat} (z : Effect.Zone n) (i : Fin n),
        under z i (Joint.trace z (p.run depth)) cs = .ret (some v) := by
  rw [checked_correct out mem]
  exact e.closed mem depth

end Fresh.Mono
