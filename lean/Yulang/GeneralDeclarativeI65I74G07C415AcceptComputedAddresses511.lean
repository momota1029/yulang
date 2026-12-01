import Yulang.GeneralDeclarativeI65I74G07CompactC415Packet511

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open Checker408 (Problem)
open ClosedResidual415 (ClosedRows RowsWire readRows415 wholeExpr residualExpr strRow)
open GeneralDeclarativeWitnessDeclaredState357 (point)
open OpenTail414 (intRow openRow)
open GeneralDeclarativeHead320 (Equation)

/-- Every physically correct position choice is accepted by the actual
old reader; it does not need the noncomputable positions from existence. -/
theorem historical_reader_accepts_all_exact_computed_row_addresses511
    (p : Problem) (a : ClosedRows p.state p.root) (w : RowsWire)
    (atOriginal : p.state.core.origins[w.original]? = some a.original)
    (atWhole : p.state.core.current.ordinary.equations[w.whole]? =
      some ⟨a.root,wholeExpr a.x a.intSlot a.y a.strSlot⟩)
    (atInt : p.state.core.current.ordinary.equations[w.intRow]? = some (intRow a.intSlot))
    (atStr : p.state.core.current.ordinary.equations[w.strRow]? = some (strRow a.strSlot))
    (atResidual : p.state.core.current.ordinary.equations[w.residualRow]? =
      some ⟨a.residual,residualExpr a.y a.strSlot⟩)
    (atSplit : p.state.core.current.ordinary.equations[w.splitRow]? =
      some (openRow a.root a.x a.intSlot a.residual)) :
    readRows415 p w = some a := by
  suffices h : (readRows415 p w).isSome = true by
    obtain ⟨real,atReal⟩ := Option.isSome_iff_exists.mp h
    have eq := Option.some.inj ((old_concrete_closed_rows_are_executable_without_the_old_wire_indices511 p real).symm.trans
      (old_concrete_closed_rows_are_executable_without_the_old_wire_indices511 p a))
    exact eq ▸ atReal
  unfold readRows415
  dsimp only
  split
  next bad =>
    rw [atOriginal] at bad
    contradiction
  next o onTape =>
    have origin := Option.some.inj (onTape.symm.trans atOriginal)
    subst o
    split
    next x i y j shape =>
      have eq := congrArg decodeOriginalClosedOrigin511 (shape.symm.trans a.source)
      change some (x,i,y,j) = some (a.x,a.intSlot,a.y,a.strSlot) at eq
      have same := Option.some.inj eq
      have xx := (Prod.mk.inj same).1; subst x
      have ii := (Prod.mk.inj (Prod.mk.inj same).2).1; subst i
      obtain ⟨yy,jj⟩ := Prod.mk.inj (Prod.mk.inj (Prod.mk.inj same).2).2
      subst y j
      split
      next bad =>
        rw [atResidual] at bad
        contradiction
      next row atRow =>
        have exactEq := Option.some.inj (atRow.symm.trans atResidual)
        subst row
        simp only at *
        simp only [a.originalRoot]
        have eqs : p.state.core.current.ordinary.equations[w.whole]? =
            some ⟨a.root,wholeExpr a.x a.intSlot a.y a.strSlot⟩ ∧
          p.state.core.current.ordinary.equations[w.intRow]? = some (intRow a.intSlot) ∧
          p.state.core.current.ordinary.equations[w.strRow]? = some (strRow a.strSlot) ∧
          p.state.core.current.ordinary.equations[w.residualRow]? = some ⟨a.residual,residualExpr a.y a.strSlot⟩ ∧
          p.state.core.current.ordinary.equations[w.splitRow]? = some (openRow a.root a.x a.intSlot a.residual) ∧
          p.state.core.current.ordinary.equations.filter (ClosedResidual415.isSplit415 a.root a.x a.intSlot) =
            [openRow a.root a.x a.intSlot a.residual] :=
          ⟨atWhole,atInt,atStr,atResidual,atSplit,a.uniqueSplit⟩
        rw [dite_eq_left eqs]
        split
        next v demand =>
          have same := (List.cons.inj (demand.symm.trans a.requested)).1
          subst v
          have real : (point a.root).lower = a.root ∧ (point a.root).center = a.root ∧
              (point a.root).upper = a.root ∧ p.root.demand.outputs = [] := ⟨rfl,rfl,rfl,a.noOutputs⟩
          have distinct : a.x ≠ a.y ∧ [a.root,a.intSlot,a.strSlot,a.residual].Nodup ∧
              (p.state.core.origins.filter fun src => src.slot == a.root).length = 1 :=
            ⟨a.different,a.distinctSlots,a.originalCount⟩
          rw [dite_eq_left real,dite_eq_left distinct]
          rfl
        next excluded => exact False.elim (excluded _ a.requested)
    next excluded =>
      exact False.elim (excluded _ _ _ _ a.source)

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
