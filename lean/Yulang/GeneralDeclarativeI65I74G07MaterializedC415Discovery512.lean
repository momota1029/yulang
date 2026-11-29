import Yulang.GeneralDeclarativeI65I74G07ExactMaterializedRawRead512
import Yulang.GeneralDeclarativeI65I74G07MaterializedOriginalC415512

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open Checker408 (Problem)
open ClosedResidual415 (ClosedRows ClosedParent ClosedChild VerifiedClosed query415)

private theorem raw_site_clear_from_original_pairs512 (s : Raw511) (site : Nat)
    (h : materializedOriginalRawSiteBitOn512 s (materializedOriginalRawAliasPairs512 s) site = false) :
    ¬ GeneralDeclarativeK2Alias321.AliasCycle s (GeneralDeclarativeGraphRows321.observed s) site :=
  (existing_raw_site_test_is_clear_exactly_without_the_original_cycle511 s site).mp
    ((original_raw_site_check_is_exact_even_through_explicit_pair_data512 s site).symm.trans h)

private theorem raw_demand_clear_from_original_pairs512 (s : State) (q : Request)
    (h : materializedOriginalRawDemandOn512 s.core.current.ordinary
        (materializedOriginalRawAliasPairs512 s.core.current.ordinary) q.demand = false) :
    ¬ RootCycle s q :=
  (existing_raw_demand_test_is_clear_exactly_without_the_original_root_cycle511 s q).mp
    ((materialized_original_raw_demand_keeps_the_existing_priority_for_every_request512
      s.core.current.ordinary q.demand).symm.trans h)

def discoverParentWithOriginalRawPairs512 {s : State} {q : Request} (a : ClosedRows s q)
    (pairs : List (Nat × Nat)) (original : pairs = materializedOriginalRawAliasPairs512 s.core.current.ordinary) :
    Option (ClosedParent a) := do
  let c ← singleVisibleOriginalCandidate511 s q
  let cur := s.core.current.ordinary
  if safe : materializedOriginalRawSiteBitOn512 cur pairs a.intSlot = false then
    readParentBodyFromSafeCandidate511 a c (raw_site_clear_from_original_pairs512 cur a.intSlot (original ▸ safe))
  else none

def discoverChildWithOriginalRawPairs512 {s : State} {q : Request} {a : ClosedRows s q} (p : ClosedParent a)
    (pairs : List (Nat × Nat)) (original : pairs = materializedOriginalRawAliasPairs512 s.core.current.ordinary) :
    Option (ClosedChild p) := do
  let c ← singleVisibleOriginalCandidate511 s (query415 q p.childRole a.residual)
  let cur := s.core.current.ordinary
  if safe : materializedOriginalRawSiteBitOn512 cur pairs a.strSlot = false then
    readChildBodyFromSafeCandidate511 p c (raw_site_clear_from_original_pairs512 cur a.strSlot (original ▸ safe))
  else none

private theorem materialized_raw_parent_equiv512 {s : State} {q : Request} (a : ClosedRows s q) :
    discoverParentWithOriginalRawPairs512 a (materializedOriginalRawAliasPairs512 s.core.current.ordinary) rfl =
      discoverClosedParent511 a := rfl

private theorem materialized_raw_child_equiv512 {s : State} {q : Request} {a : ClosedRows s q} (p : ClosedParent a) :
    discoverChildWithOriginalRawPairs512 p (materializedOriginalRawAliasPairs512 s.core.current.ordinary) rfl =
      discoverClosedChild511 p := rfl

def discoverClosedWithMaterializedRawPairs512 (p : Problem) : Option (VerifiedClosed p) :=
  let s := p.state.core.current.ordinary
  let pairs := materializedOriginalRawAliasPairs512 s
  if rootClear : materializedOriginalRawDemandOn512 s pairs p.root.demand = false then do
    let rows ← discoverClosedRows511 p
    let parent ← discoverParentWithOriginalRawPairs512 rows pairs rfl
    let child ← discoverChildWithOriginalRawPairs512 parent pairs rfl
    let sub := query415 p.root parent.childRole rows.residual
    if childClear : materializedOriginalRawDemandOn512 s pairs sub.demand = false then
      some ⟨rows,parent,child,raw_demand_clear_from_original_pairs512 p.state p.root rootClear,
        raw_demand_clear_from_original_pairs512 p.state sub childClear⟩
    else none
  else none

theorem exact_materialized_raw_discovery_returns_the_same_dependent_original_source512 (p : Problem) :
    discoverClosedWithMaterializedRawPairs512 p = discoverOldClosedSelection511 p := rfl

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
