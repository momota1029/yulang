import Yulang.GeneralDeclarativeI65I74ResidualSyntax508
import Yulang.GeneralDeclarativeI65I74ProjectedAliasClosure496

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeOrigins321 (restriction)
open GeneralDeclarativeLowerKnown321 (alias_mono)
open GeneralDeclarativeWitnessOrigins350 (Table Attached attach visible_iff support)
open OpenTail414 (projectedAliasGraph496 projected_alias_graph_exact496)
open GeneralDeclarativeCompoundSources338 (Anchored)
open GeneralNominalCenteredHeadMatExpressions (Expr)
open GeneralDeclarativeWitnessLiteral349 (eqExpr eq_expr)

/-- Physical slots and owner IDs, not indices in a filtered list that shift
when some other owner is released. -/
inductive SourceRowRef508 where
  | authored (row : Nat)
  | produced (row owner : Nat)
  deriving DecidableEq

def readSourceRow508 (t : Table) : SourceRowRef508 → Option Equation
  | .authored i => t.authored[i]?
  | .produced i owner => do
    let x ← t.produced[i]?
    if x.2 = owner ∧ owner ∈ t.released then some x.1 else none

theorem source_row_ref_is_visible_at_its_actual_owner508
    {t : Table} {w : SourceRowRef508} {e : Equation} (h : readSourceRow508 t w = some e) :
    e ∈ GeneralDeclarativeWitnessOrigins350.visible t := by
  cases w with
  | authored i =>
    exact List.mem_append_left _ (List.mem_of_getElem? h)
  | produced i owner =>
    obtain ⟨x,seen,more⟩ := Option.bind_eq_some_iff.mp h
    split at more
    · rename_i ok
      cases more
      exact List.mem_append_right _ (List.mem_map.mpr ⟨x,List.mem_filter.mpr
        ⟨List.mem_of_getElem? seen,by
          change t.released.contains x.2 = true
          exact List.contains_iff_mem.mpr (ok.1.symm ▸ ok.2)⟩,rfl⟩)
    · contradiction

theorem every_visible_old_row_has_an_actual_physical_ref508 (t : Table) (e : Equation)
    (h : e ∈ GeneralDeclarativeWitnessOrigins350.visible t) : ∃ w, readSourceRow508 t w = some e := by
  rcases List.mem_append.mp h with authored|released
  · obtain ⟨j,atJ⟩ := List.mem_iff_getElem?.mp authored
    exact ⟨.authored j,atJ⟩
  · obtain ⟨pair,hPair,eq⟩ := List.mem_map.mp released
    obtain ⟨stored,done⟩ := List.mem_filter.mp hPair
    obtain ⟨j,atJ⟩ := List.mem_iff_getElem?.mp stored
    exact ⟨.produced j pair.2,by simp [readSourceRow508,atJ,List.contains_iff_mem.mp done,eq]⟩

theorem projected_alias_query_matches_the_independent_backing508
    {p : FullProblem} (s : SourceLedger502 p) (a b : Nat) :
    projectedAliasGraph496 p.old.state.core.current.ordinary s.table a b = true ↔
    GeneralDeclarativeLowerKnown321.Alias (restriction s.backed) a b := by
  obtain ⟨physical⟩ := s.tableAttached
  rw [projected_alias_graph_exact496 physical]
  exact ⟨fun h => alias_mono (s := restriction (support physical)) (t := restriction s.backed)
    rfl (fun e seen => (s.visible e).mp ((visible_iff physical e).mp seen)) h,
    fun h => alias_mono (s := restriction s.backed) (t := restriction (support physical))
      rfl (fun e seen => (visible_iff physical e).mpr ((s.visible e).mpr seen)) h⟩

def readAnchoredRhs508 {p : FullProblem} (s : SourceLedger502 p) (n : Nat)
    (w : SourceRowRef508) : Option Expr := do
  let e ← readSourceRow508 s.table w
  if projectedAliasGraph496 p.old.state.core.current.ordinary s.table n e.left then some e.right else none

theorem backed_rhs_receipt_uses_actual_physical_authority508
    {p : FullProblem} (s : SourceLedger502 p) (n : Nat) (w : SourceRowRef508) (e : Expr)
    (found : readAnchoredRhs508 s n w = some e) :
    Anchored (restriction s.backed) n e := by
  obtain ⟨row,hRow,tail⟩ := Option.bind_eq_some_iff.mp found
  split at tail
  · rename_i h
    cases tail
    exact ⟨row.left,(projected_alias_query_matches_the_independent_backing508 s n row.left).mp h,
      (s.visible row).mp (source_row_ref_is_visible_at_its_actual_owner508 hRow)⟩
  · contradiction

theorem every_actual_anchored_rhs_has_a_backed_physical_receipt508
    {p : FullProblem} (s : SourceLedger502 p) (n : Nat) (e : Expr)
    (h : Anchored (restriction s.backed) n e) :
    ∃ w, readAnchoredRhs508 s n w = some e := by
  obtain ⟨named,linked,backed⟩ := h
  obtain ⟨w,read⟩ := every_visible_old_row_has_an_actual_physical_ref508 s.table _
    ((s.visible _).mpr backed)
  exact ⟨w,by simp [readAnchoredRhs508,read,
    (projected_alias_query_matches_the_independent_backing508 s n named).mpr linked]⟩

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
