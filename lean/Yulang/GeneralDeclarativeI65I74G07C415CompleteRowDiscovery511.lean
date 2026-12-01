import Yulang.GeneralDeclarativeI65I74G07C415AcceptComputedAddresses511

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open Checker408 (Problem)
open ClosedResidual415 (ClosedRows RowsWire readRows415 wholeExpr residualExpr strRow)
open GeneralDeclarativeHead320 (Equation)
open OpenTail414 (intRow openRow)

private theorem the_first_exact_occurrence_really_indexes_the_literal_value511 {A : Type}
    [DecidableEq A] {ys : List A} {actual : A} (inside : actual ∈ ys) :
    ∃ i, ys.findIdx? (fun o => decide (o=actual)) = some i ∧ ys[i]? = some actual := by
  have found := List.findIdx?_eq_some_of_exists (xs:=ys) (p:=fun o => decide (o=actual)) ⟨actual,inside,by simp⟩
  obtain ⟨iIn,hit,_⟩ := List.findIdx?_eq_some_iff_getElem.mp found
  have eq : ys[ys.findIdx (fun o => decide (o=actual))]'iIn = actual := of_decide_eq_true hit
  exact ⟨_,found,(List.getElem?_eq_getElem iIn).trans (congrArg some eq)⟩

theorem computed_closed_row_positions_replay_every_original_source_rows_object511
    (p : Problem) (v : ClosedRows p.state p.root) :
    ∃ w, computeHistoricalC415RowAddresses511 p v = some w ∧ readRows415 p w = some v := by
  let s := p.state.core
  let rows := s.current.ordinary.equations
  let predicate := fun o : GeneralDeclarativeI65.Origin => o.slot == v.root
  have received := List.findIdx?_eq_some_of_exists (xs:=s.origins) (p:=predicate) ⟨v.original,v.actualOriginal,
    by simp [predicate,v.originalRoot]⟩
  obtain ⟨inTape,matched,_⟩ := List.findIdx?_eq_some_iff_getElem.mp received
  let index := s.origins.findIdx predicate
  have newMember : s.origins[index]'inTape ∈ s.origins.filter predicate :=
    List.mem_filter.mpr ⟨List.getElem_mem _,matched⟩
  have only : s.origins.filter predicate = [v.original] := (bitsOfOldRows511 p v).origin
  rw [only] at newMember
  have orig : s.origins[index]? = some v.original :=
    (List.getElem?_eq_getElem inTape).trans (congrArg some (List.mem_singleton.mp newMember))
  obtain ⟨whole,wholeFound,wholeRead⟩ := the_first_exact_occurrence_really_indexes_the_literal_value511 v.whole
  obtain ⟨intPos,intFound,intRead⟩ := the_first_exact_occurrence_really_indexes_the_literal_value511 v.integer
  obtain ⟨strPos,strFound,strRead⟩ := the_first_exact_occurrence_really_indexes_the_literal_value511 v.string
  obtain ⟨residual,residualFound,residualRead⟩ := the_first_exact_occurrence_really_indexes_the_literal_value511 v.retainedResidual
  obtain ⟨splitPos,splitFound,splitRead⟩ := the_first_exact_occurrence_really_indexes_the_literal_value511 v.retainedSplit
  let w : RowsWire := ⟨index,whole,intPos,strPos,residual,splitPos⟩
  refine ⟨w,?_,historical_reader_accepts_all_exact_computed_row_addresses511 p v w
    orig wholeRead intRead strRead residualRead splitRead⟩
  change (do
    let a ← s.origins.findIdx? predicate
    let b ← rows.findIdx? (fun e => decide (e = ⟨v.root,wholeExpr v.x v.intSlot v.y v.strSlot⟩))
    let c ← rows.findIdx? (fun e => decide (e = intRow v.intSlot))
    let d ← rows.findIdx? (fun e => decide (e = strRow v.strSlot))
    let f ← rows.findIdx? (fun e => decide (e = ⟨v.residual,residualExpr v.y v.strSlot⟩))
    let g ← rows.findIdx? (fun e => decide (e = openRow v.root v.x v.intSlot v.residual))
    pure (⟨a,b,c,d,f,g⟩ : RowsWire)) = some w
  change s.origins.findIdx? predicate = some index at received
  dsimp only [rows,s] at *
  simp [received,wholeFound,intFound,strFound,residualFound,splitFound,w]

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
