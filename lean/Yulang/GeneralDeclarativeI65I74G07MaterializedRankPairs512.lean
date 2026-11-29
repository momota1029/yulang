import Yulang.GeneralDeclarativeI65I74G07ExactOriginalRankProduction512

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508

open OpenTail414.FiniteClosure496 (Graph lookup closeTable tabulate run)

def materializeClosedPairs512 (points : List Nat) (g : Graph) : List (Nat × Nat) :=
  let once := points.eraseDups
  closeTable once once (tabulate once g)

theorem materializing_then_reading_expected_pair_data_is_exactly_the_old_closure512
    (points : List Nat) (g : Graph) :
    lookup (materializeClosedPairs512 points g) = run points g := rfl

structure MaterializedOriginalTables512 where
  boundPairs : List (Nat × Nat)
  points : List Nat
  tracePairs : List (Nat × Nat)

def buildMaterializedOriginalTables512 (s : Raw511) (anchor : Nat) : MaterializedOriginalTables512 :=
  let d := materializeClosedPairs512 (mixedBoundPool512 s) (lookup (mixedBoundEdges512 s))
  let p := originalMixedStructuralPool512 s anchor
  let r := materializeClosedPairs512 p (cachedMixedStructuralOn512 s (lookup d))
  ⟨d,p,r⟩

def MaterializedOriginalTables512.read (t : MaterializedOriginalTables512) : SharedOriginalRankTables512 :=
  ⟨lookup t.boundPairs,t.points,lookup t.tracePairs⟩

theorem reading_materialized_original_tables_is_exactly_reading_the_shared_graph512
    (s : Raw511) (anchor : Nat) :
    (buildMaterializedOriginalTables512 s anchor).read = sharedOriginalRankTables512 s anchor := rfl

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
