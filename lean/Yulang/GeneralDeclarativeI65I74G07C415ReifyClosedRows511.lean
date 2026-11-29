import Yulang.GeneralDeclarativeI65I74G07C415ReadShapes511

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508

open Checker408 (Problem)
open ClosedResidual415 (ClosedRows RowsWire readRows415 wholeOriginal wholeExpr residualExpr strRow)
open GeneralDeclarativeWitnessDeclaredState357 (point)
open OpenTail414 (intRow openRow)
open GeneralDeclarativeHead320 (Equation)

theorem exact_actual_closed_rows_have_physical_addresses_for_the_historical_packet511
    (p : Problem) (a : ClosedRows p.state p.root) :
    ∃ w : RowsWire, readRows415 p w = some a := by
  obtain ⟨original,atOriginal⟩ := List.getElem?_of_mem a.actualOriginal
  obtain ⟨whole,atWhole⟩ := List.getElem?_of_mem a.whole
  obtain ⟨integer,atInt⟩ := List.getElem?_of_mem a.integer
  obtain ⟨string,atStr⟩ := List.getElem?_of_mem a.string
  obtain ⟨rest,atResidual⟩ := List.getElem?_of_mem a.retainedResidual
  obtain ⟨splitPos,atSplit⟩ := List.getElem?_of_mem a.retainedSplit
  let w : RowsWire := ⟨original,whole,integer,string,rest,splitPos⟩
  refine ⟨w,?_⟩
  suffices h : (readRows415 p w).isSome = true by
    obtain ⟨real,atReal⟩ := Option.isSome_iff_exists.mp h
    have eq := Option.some.inj ((old_concrete_closed_rows_are_executable_without_the_old_wire_indices511 p real).symm.trans
      (old_concrete_closed_rows_are_executable_without_the_old_wire_indices511 p a))
    exact eq ▸ atReal
  unfold readRows415
  dsimp only [w]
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
        have eqs : p.state.core.current.ordinary.equations[whole]? =
            some ⟨a.root,wholeExpr a.x a.intSlot a.y a.strSlot⟩ ∧
          p.state.core.current.ordinary.equations[integer]? = some (intRow a.intSlot) ∧
          p.state.core.current.ordinary.equations[string]? = some (strRow a.strSlot) ∧
          p.state.core.current.ordinary.equations[rest]? = some ⟨a.residual,residualExpr a.y a.strSlot⟩ ∧
          p.state.core.current.ordinary.equations[splitPos]? = some (openRow a.root a.x a.intSlot a.residual) ∧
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
