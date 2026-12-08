import Yulang.I145ExactDataVisitC698
import Yulang.I144FamilyHandoffProofC695

/-! A universal semantic comparison for the checked public readback of
the data subfragment, also after the real C695 family deferral.
This deliberately does not assert that checked readback always succeeds. -/
namespace Yulang.I145.C698.Relation

open Core.PresenceGeneration
open CommonEffectRequestGeneration (Computation)
open Yulang.I141.C675 (Resolved)
open Yulang.I143.C688
open Yulang.I145.C697.Emitter
open Yulang.I145.C697.Emitter.FiniteAdapter (Rigid Ready)


def fixedCap (v : Fin n → Common.Ty) : Rigid n → Computation
  | .center c => (v c,Common.rowEmpty)
  | .stray _ => (.bottom,Common.rowEmpty)

def valuationOf (cap : Rigid n → Computation) (locals : Fin cutoff → Computation) (j : Nat) :=
  if h : j < cutoff then locals ⟨j,h⟩ else cap (.stray j)

theorem decoder_agrees (v : Fin n → Common.Ty) (locals : Fin cutoff → Computation) :
    FiniteAdapter.semantics 1 cutoff (fixedCap v) locals =
      decode v (valuationOf (fixedCap v) locals) := by
  funext name
  cases name with
  | operation _ => rfl
  | parameter a => cases a <;> rfl

theorem checked_data_models (table : Table n) (ast : Resolved 1) (data : Data ast)
    (z : {d : Ready n // FiniteAdapter.visible d = true})
    (ran : FiniteAdapter.checkedPreview table ast = some z)
    (v : Fin n → Common.Ty) (out : Computation) :
    CommonEffectRecursiveSource.Typing
      (Yulang.I144.C693.GenericFamily.semantics (Yulang.I144.C693.GenericFamily.fromFamily table) v)
      [] ast.embed out ↔
    ∃ f : Fin z.val.cutoff → Computation, z.val.Up 1 (fixedCap v) f out := by
  obtain ⟨actual,visited,compare⟩ := FiniteAdapter.complete_checked_ledger table ast z ran (fixedCap v) out
  have run := (FiniteAdapter.actual_visited_ledger table ast actual visited).1
  have sem (locals : Fin actual.limit → Computation) :=
    (data_visit_exact table v (valuationOf (fixedCap v) locals) ast data [] 0 actual.limit actual.before run).2.2 out
  apply Iff.trans _ compare.symm
  constructor
  · intro typed
    let locals : Fin actual.limit → Computation := fun _ => (.bottom,Common.rowEmpty)
    refine ⟨locals,?_⟩
    rw [decoder_agrees]
    exact (sem locals).mp typed
  · rintro ⟨locals,code⟩
    rw [decoder_agrees] at code
    exact (sem locals).mpr code

open Yulang.I144.C690
open Yulang.I144.C695 (Receipt)
open Yulang.I144.C690.Fragment (Program)
open Yulang.I144.C695
open Yulang.I143.C689

theorem actual_deferred_data_readback (i : SymbolicEntry.Input n) (data : Data i.ast)
    (r : Receipt (Program.family (s := 1) i)) (accepted : FamilyHandoff.run i = .resumed r)
    (z : {d : Ready n // FiniteAdapter.visible d = true})
    (ran : FiniteAdapter.checkedPreview i.table i.ast = some z) (v : Fin n → Common.Ty) (out : Computation) :
    FamilyHandoff.start i = .deferred r.before ∧
      (r.before.Holds v out ↔ ∃ f : Fin z.val.cutoff → Computation, z.val.Up 1 (fixedCap v) f out) ∧
      (r.plan.Up v out ↔ ∃ f : Fin z.val.cutoff → Computation, z.val.Up 1 (fixedCap v) f out) := by
  have genuine := FamilyHandoff.authentic_models i r accepted
  have read := checked_data_models i.table i.ast data z ran v out
  rw [Yulang.I144.C693.GenericFamily.from_family_semantics] at read
  have con := (Rejection.deferred_models r.before v out).trans read
  exact ⟨genuine.1,con,(genuine.2 v out).symm.trans con⟩

end Yulang.I145.C698.Relation
