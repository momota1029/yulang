import Fresh.EffectLinkRecExport
import Fresh.EffectLinkContract

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Rec
open Yulang Fresh.Interval

open Joint Defaults

structure Module where
  defs : Definitions
  fns : Functions
  body : Uses fns
  captured : Store := empty

namespace Module
variable (e : Module) {S : Type}

def block := e.defs.link e.fns e.body e.captured

def infer := e.block.pruned
def check := e.block.check

/-- The execution plan comes from inference. Only evaluation takes
    a depth budget. Separate top-level invocations start at full depth. -/
def run (r : Result e.block.size) (depth : Nat) :=
  e.block.run (e.defs.implementation r.group.plan depth)

theorem principal (ρ n) (tg : Graph 0 S) (target : Layer 0 S) (row) :
    (∃ r ∈ e.infer, r.Offers ρ ∧ r.report.remaining = n ∧
      r.report.answer.types.Instance Structural.rowLe tg target ∧ r.report.row ⊆ row) ↔
      e.block.Instance ρ n tg target row := by
  rw [infer,e.block.pruned_eq,e.block.principal]

theorem failed : e.infer = [] ↔ ¬ e.block.HasSolution := by
  rw [infer,e.block.pruned_eq,e.block.failed]

theorem same_run {r s} (h : r ∈ e.infer) (k : s ∈ e.infer) (depth) :
    e.run r depth = e.run s depth := by
  rw [infer,e.block.pruned_eq] at h k
  rw [run,run,(Block.fixed h k).1]

theorem safe {r} (h : r ∈ e.infer) (depth) :
    Bounded r.report.ops (Post r.report.Supports) (e.run r depth) := by
  rw [infer,e.block.pruned_eq] at h
  exact e.block.safe h (e.block.witnessed h)
    (e.defs.respects (Block.resolved h) depth _ _ _ _)

theorem checked_safe {cs out r} (h : r ∈ e.check cs out) (depth) :
    Bounded r.report.ops (Post r.report.Supports)
      (handleAll (e.run r depth) (cs.map Catcher.arm)) := by
  obtain ⟨_,_,a,mem,rfl⟩ := (e.block.checked ..).mp h
  exact e.block.checked_safe h (e.block.witnessed (r := a) mem)
    (e.defs.respects (Block.resolved (r := a) mem) depth _ _ _ _)

theorem closed {cs r} (h : r ∈ e.check cs (.only [])) (depth) :
    ∃ v, handleAll (e.run r depth) (cs.map Catcher.arm) = .done v ∧
      Post r.report.Supports v ∧
      ∀ {n : Nat} (z : Zone n) (i : Fin n),
        under z i (Joint.trace z (e.run r depth)) cs = .ret (some v) := by
  obtain ⟨_,_,a,mem,rfl⟩ := (e.block.checked ..).mp h
  exact e.block.checked_closed h (e.block.witnessed (r := a) mem)
    (e.defs.respects (Block.resolved (r := a) mem) depth _ _ _ _)

end Module

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Rec
