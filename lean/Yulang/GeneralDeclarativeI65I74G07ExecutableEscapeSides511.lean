import Yulang.GeneralDeclarativeI65I74G07ExecutableBoundGrades511

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open GeneralDeclarativeLowerKnown321 (Alias)
open SplitEscape446 (nonemptyReaches desiredSide)
open OpenTail414 (rawAliasGraph496 raw_alias_graph_exact496 rawStructuralPool496
  initialRawStructuralGraph496 raw_structural_graph_contained496 raw_nonempty_walk_exact496)

def reachesNonemptyInRaw511 (s : Raw511) (site n : Nat) : Bool :=
  let pool := rawStructuralPool496 s site
  let reachable := OpenTail414.FiniteClosure496.run pool (initialRawStructuralGraph496 s site)
  let aliased := rawAliasGraph496 s
  pool.any fun last => reachable site last && aliased last n

theorem computed_nonempty_raw_reach_uses_the_exact_original_path511 (s : Raw511) (site name : Nat) :
    reachesNonemptyInRaw511 s site name = true ↔ nonemptyReaches s site name := by
  simp only [reachesNonemptyInRaw511,List.any_eq_true,Bool.and_eq_true,
    OpenTail414.FiniteClosure496.run_exact (raw_structural_graph_contained496 s site),
    raw_alias_graph_exact496]
  have start : site ∈ rawStructuralPool496 s site := List.mem_cons_self
  constructor
  · rintro ⟨last,_,reaches,whereAt⟩
    obtain ⟨first,edge,path⟩ := (raw_nonempty_walk_exact496 s site site last start).mp reaches
    exact ⟨first,last,edge,path,whereAt⟩
  · rintro ⟨first,last,edge,path,whereAt⟩
    have reach := (raw_nonempty_walk_exact496 s site site last start).mpr ⟨first,edge,path⟩
    have goes := OpenTail414.FiniteClosure496.close_complete (raw_structural_graph_contained496 s site) reach
    have lastIn := (OpenTail414.FiniteClosure496.close_contained (raw_structural_graph_contained496 s site) _
      _ _ goes).2
    exact ⟨last,lastIn,reach,whereAt⟩

def executableEscapeSide511 (s : Raw511) (site name : Nat) : Nat :=
  if rawAliasGraph496 s site name then 0
  else if reachesNonemptyInRaw511 s site name then 1 else 2

theorem executable_side_is_the_original_three_colour_semantics511 (s : Raw511) (site n : Nat) :
    executableEscapeSide511 s site n = desiredSide s site n := by
  classical
  have a := raw_alias_graph_exact496 s site n
  have r := computed_nonempty_raw_reach_uses_the_exact_original_path511 s site n
  cases atAlias : rawAliasGraph496 s site n
  · have notAlias : ¬ GeneralDeclarativeLowerKnown321.Alias s site n := by intro yes; have d := a.mpr yes; simp [atAlias] at d
    cases atReach : reachesNonemptyInRaw511 s site n
    · have notPath : ¬ nonemptyReaches s site n := by intro yes; have d := r.mpr yes; simp [atReach] at d
      simp [executableEscapeSide511,desiredSide,atAlias,atReach,notAlias,notPath]
    · have path := r.mp atReach
      simp [executableEscapeSide511,desiredSide,atAlias,atReach,notAlias,path]
  · have loc := a.mp atAlias
    simp [executableEscapeSide511,desiredSide,atAlias,loc]

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
