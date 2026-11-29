import Yulang.GeneralDeclarativeI65I74G06ProjectedMeaning498

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open RetainedFull445 (FullProblem)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeOrigins321 (Supported)
open GeneralDeclarativeI65 (DeepHead)
open CommonRoleOutermostResolver (All₂)

theorem g06_an_original_correlated_where_refutes_conflict_for_that_candidate498
    {p : FullProblem} {completed : Nat → Prop}
    {source : Supported p.old.state.core.current.ordinary completed}
    {reader : G06ReadConflict498} {known : G06ConflictKey498 → Prop}
    (conflicts : G06ConflictInputExact498 source reader known)
    (m : Model) (fit : Fits p.old.state m)
    (site : G06OriginalSite498 p) (checked : G06CorrelatedRead498 site)
    (key : G06ConflictKey498) (sameCell : key.index = site.index) :
    ¬ known key := by
  intro positive
  obtain ⟨d,_,_,candidate,_,_,_,_,_,_,_,notMatched⟩ := conflicts.2 key positive
  rw [sameCell] at candidate
  have equal : site.frame.decl = d := Option.some.inj (site.original.1.symm.trans candidate.1)
  exact notMatched m fit site.frame.input (equal ▸ checked.2.1)

theorem g06_one_fitting_candidate_cannot_have_a_positive_mismatch_and_availability498
    {p : FullProblem} {completed : Nat → Prop}
    {source : Supported p.old.state.core.current.ordinary completed}
    {reader : G06ReadConflict498} {known : G06ConflictKey498 → Prop}
    {allow : G06FrameAuthority498 p}
    (conflicts : G06ConflictInputExact498 source reader known)
    (m : Model) (fit : Fits p.old.state m) (loc : G06SiteKey498) (x : G06ConflictKey498)
    (sameIndex : x.index = loc.index) :
    (G06LocalMeaning498 source allow known (.delayed loc) ∨
       G06LocalMeaning498 source allow known (.ready loc)) →
    ¬ G06LocalMeaning498 source allow known (.positiveMismatch x) := by
  intro read negative
  have actual : ∃ a : G06OriginalSite498 p, a.key = loc ∧ G06CorrelatedRead498 a := by
    rcases read with before|after
    · obtain ⟨_,a,_,located,correlated,_⟩ := before
      exact ⟨a,located,correlated⟩
    · obtain ⟨_,a,_,located,correlated,_⟩ := after
      exact ⟨a,located,correlated⟩
  obtain ⟨a,located,correlated⟩ := actual
  have pos : x.index = a.index := sameIndex.trans (congrArg G06SiteKey498.index located).symm
  exact g06_an_original_correlated_where_refutes_conflict_for_that_candidate498 conflicts m fit
    a correlated x pos negative.2

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
