import Yulang.GeneralDeclarativeI65I74G07RawAliasCallback513
import Yulang.GeneralDeclarativeI65I74G07ConnectedAuthoredControls513

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508

open Checker408 (Problem)
open ClosedResidual415 (ClosedRows ClosedParent ClosedChild VerifiedClosed query415)
open OpenTail414 (checkRawSiteCycle496)

private theorem callback_site_clear513 (s : Raw511) (read : Nat → Bool)
    (proof : ∀ n, read n = checkRawSiteCycle496 s n) (site : Nat) (clear : read site = false) :
    ¬ GeneralDeclarativeK2Alias321.AliasCycle s (GeneralDeclarativeGraphRows321.observed s) site :=
  (existing_raw_site_test_is_clear_exactly_without_the_original_cycle511 s site).mp
    ((proof site).symm.trans clear)

private theorem callback_demand_clear513 (s : State) (q : Request) (read : Nat → Bool)
    (proof : ∀ n, read n = checkRawSiteCycle496 s.core.current.ordinary n)
    (clear : originalDemandThroughSiteRead513 read q.demand = false) : ¬RootCycle s q :=
  (existing_raw_demand_test_is_clear_exactly_without_the_original_root_cycle511 s q).mp
    ((any_pointwise_exact_site_read_gives_the_same_complete_raw_demand_bit513 _ read proof q.demand).symm.trans clear)

def parentThroughOldRawCallback513 {s : State} {q : Request} (a : ClosedRows s q)
    (read : Nat → Bool) (agree : ∀ n, read n = checkRawSiteCycle496 s.core.current.ordinary n) :
    Option (ClosedParent a) := do
  let c ← singleVisibleOriginalCandidate511 s q
  if safe : read a.intSlot = false then
    readParentBodyFromSafeCandidate511 a c (callback_site_clear513 _ read agree _ safe)
  else none

def childThroughOldRawCallback513 {s : State} {q : Request} {a : ClosedRows s q} (p : ClosedParent a)
    (read : Nat → Bool) (agree : ∀ n, read n = checkRawSiteCycle496 s.core.current.ordinary n) :
    Option (ClosedChild p) := do
  let c ← singleVisibleOriginalCandidate511 s (query415 q p.childRole a.residual)
  if safe : read a.strSlot = false then
    readChildBodyFromSafeCandidate511 p c (callback_site_clear513 _ read agree _ safe)
  else none

def discoverC415ThroughExactOldRawCallback513 (p : Problem) (read : Nat → Bool)
    (agree : ∀ n, read n = checkRawSiteCycle496 p.state.core.current.ordinary n) :
    Option (VerifiedClosed p) :=
  if rootClear : originalDemandThroughSiteRead513 read p.root.demand = false then do
    let rows ← discoverClosedRows511 p
    let parent ← parentThroughOldRawCallback513 rows read agree
    let child ← childThroughOldRawCallback513 parent read agree
    let sub := query415 p.root parent.childRole rows.residual
    if childClear : originalDemandThroughSiteRead513 read sub.demand = false then
      some ⟨rows,parent,child,callback_demand_clear513 p.state p.root read agree rootClear,
        callback_demand_clear513 p.state sub read agree childClear⟩
    else none
  else none

theorem any_exact_raw_callback_returns_the_entire_same_dependent_C415_discovery513
    (p : Problem) (read : Nat → Bool)
    (agree : ∀ n, read n = checkRawSiteCycle496 p.state.core.current.ordinary n) :
    discoverC415ThroughExactOldRawCallback513 p read agree = discoverOldClosedSelection511 p := by
  have equality := funext agree
  subst read
  rfl

def discoverC415WithRawRepresentativeTable513 (p : Problem) : Option (VerifiedClosed p) :=
  let s := p.state.core.current.ordinary
  let t := materializedRawAliasRepresentativeTable513 s
  discoverC415ThroughExactOldRawCallback513 p (originalSiteWithRepresentativeTable513 s t)
    (the_representative_table_accepts_exactly_the_same_old_raw_site_cycle_bit513 s)

theorem original_raw_representative_storage_cannot_change_a_single_C415_discovery513 (p : Problem) :
    discoverC415WithRawRepresentativeTable513 p = discoverOldClosedSelection511 p :=
  any_exact_raw_callback_returns_the_entire_same_dependent_C415_discovery513 p _ _

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
