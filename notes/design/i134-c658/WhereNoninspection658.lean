import OpaqueElection657
import OpaqueBoundary657

open C657Opaque
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653

namespace C658Where

/-- A conservative syntactic barrier for the existing direct capture
detector. It is not a proof of where-clause satisfaction or admission. -/
def DisjointDirectArgs (h : HeadRead) (ws : List WhereAt) : Prop :=
  ∀ w ∈ ws, ∀ n, Pat.var n ∈ w.clause.args → n ∉ h.head.first.vars

theorem no_direct_cycle_if_disjoint658 {h : HeadRead} {ws : List WhereAt} (v : Shape)
    (closed : DisjointDirectArgs h ws) : ¬ WhereCycleWritten h v ws := by
  rintro ⟨_,w,wm,n,nm,cycle⟩
  obtain ⟨c,hc,cn,_⟩ := (capture_cyclic_value_iff h.head.first v 0
    ⟨h.headerSite.lo,h.headerSite.hi⟩ [] n).mpr cycle
  have mem : c.name ∈ (capForWhere h v).map Captured.name := List.mem_map.mpr ⟨c,hc,rfl⟩
  have vars := (captured_names_sublist h.head.first v 0 ⟨h.headerSite.lo,h.headerSite.hi⟩ []).subset mem
  exact closed w wm n nm (cn ▸ vars)

/-- The already-known opaque roster still determines the direct where
election when its checked syntactic guards forbid all direct uses of
first-position captures. This statement is about the existing shape
algorithm only, not general K2, premise satisfaction, or original
nominal/literal fallback being extended to any where clauses. -/
theorem opaque_where_guarded658 {label : String} {rows : List (HeadRead × List WhereAt)}
    {r : OriginalElection} (observed : runOpaqueElection label (rows.map Prod.fst) = some r)
    (closed : ∀ p ∈ rows, DisjointDirectArgs p.1 p.2) (payload : Shape) :
    WhereElectionWritten (.record label payload) rows r := by
  exact Or.inr ⟨fun p mem => no_direct_cycle_if_disjoint658 _ (closed p mem),
    opaque_result_agrees_with_every_payload657 _ _ _ observed payload⟩

theorem opaque_where_result_uniform658 {label : String} {rows : List (HeadRead × List WhereAt)}
    {r : OriginalElection} (observed : runOpaqueElection label (rows.map Prod.fst) = some r)
    (closed : ∀ p ∈ rows, DisjointDirectArgs p.1 p.2) (x y : Shape) :
    whereElection (.record label x) rows = whereElection (.record label y) rows := by
  have a := (where_election_exact _ _ _).mpr (opaque_where_guarded658 observed closed x)
  have b := (where_election_exact _ _ _).mpr (opaque_where_guarded658 observed closed y)
  exact a.trans b.symm

private def closedRequest : WhereAt := ⟨⟨"Q",[.nominal "E"],none⟩,⟨"abstract-only",0,0,1⟩⟩

/-- A nonempty closed where request leaves this direct observation
unchanged; the captured 'a' control still fails. Neither example
asserts a user can admit the abstract clauses in the source grammar. -/
theorem closed_where_not_captured_control658 :
    whereElection (.record "w" (.nominal "T")) [(C657Fallback.rowHead,[closedRequest])] =
      .kept C657Fallback.rowHead ∧
    whereElection (.record "w" (.cycle 0)) [(C657Fallback.rowHead,[closedRequest])] =
      .kept C657Fallback.rowHead ∧
    whereElection (.record "w" (.cycle 0)) [(C657Fallback.rowHead,[C657Fallback.childWhere])] =
      .rejectedK2 := by decide

#print axioms no_direct_cycle_if_disjoint658
#print axioms opaque_where_guarded658
#print axioms opaque_where_result_uniform658
#print axioms closed_where_not_captured_control658
end C658Where
