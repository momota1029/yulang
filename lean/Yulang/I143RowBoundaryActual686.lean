import Yulang.I143RowKeyCut686
import Yulang.I143HandlerFiniteRows685

namespace Yulang.I143.C686.RowBoundaryActual
open Common (Row Ty rowEmpty rowLe)
open Core.PresenceGeneration (TyTerm)
open CommonEffectRequestGeneration (Computation)
open Yulang.I143.C685
open Yulang.I143.C682
open Yulang.I142.C677 (Declarative)

def executableLeft : TyTerm (Fin 2) := .arrow .bottom .empty .top .empty
def executableRight : TyTerm (Fin 2) :=
  .union (.arrow .bottom (.var 0) .top .empty) (.arrow .bottom (.var 1) .top .empty)

theorem retained_type_atom (env : Fin 2 → Computation) :
    Common.Subtype (executableLeft.eval Common.model env) (executableRight.eval Common.model env) ↔
      DisjointRows.Disjoint (env 0).2 (env 1).2 := by
  let A := (env 0).2
  let B := (env 1).2
  constructor
  · intro h
    exact (DisjointRows.arrow_exact A B 1 1).mp (h 1 1)
  · intro disjoint d r
    cases d with
    | zero =>
      change CommonFinite.ProducerLeAt rowLe r (Common.observeTy 0 (C685.RowSeparator.inner rowEmpty))
        (.union (.arrow .bottom A .bottom rowEmpty) (.arrow .bottom B .bottom rowEmpty))
      rw [SymbolicDomain.exact]
      refine ⟨⟨rfl,fun p x => disjoint p x,fun _ _ v => v⟩,?_⟩
      cases r <;> rfl
    | succ d =>
      exact (DisjointRows.arrow_exact A B (d+1) r).mpr disjoint

theorem exact_parameter_family (key : Nat) (R : Row) :
    Declarative (Actual.input key HandlerExact.authored)
        (HandlerFiniteRows.outer key R,rowEmpty) ↔ rowLe C685.ArrowShape.rowAll R := by
  refine (HandlerExact.least_exact key _).trans ?_
  change Common.Subtype (HandlerFiniteRows.outer key C685.ArrowShape.rowAll)
      (HandlerFiniteRows.outer key R) ∧ rowLe rowEmpty rowEmpty ↔ _
  rw [HandlerFiniteRows.outer_order]
  exact ⟨And.left,fun h => ⟨h,Common.rowLe_refl _⟩⟩

theorem no_row_only_guard_for_parameter_family {ι : Type}
    (key : Nat) (guards : ι → RowKeyCut.UnaryClause) :
    ¬ ∀ R, Declarative (Actual.input key HandlerExact.authored)
        (HandlerFiniteRows.outer key R,rowEmpty) ↔ ∃ i, (guards i).holds R := by
  intro h
  exact RowKeyCut.no_full_guard guards (fun R => (exact_parameter_family key R).symm.trans (h R))

end Yulang.I143.C686.RowBoundaryActual
