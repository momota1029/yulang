import Yulang.GeneralDeclarativeI65I74G21OlderSourcePositiveHeads549
import Yulang.GeneralDeclarativeI65I74G21MaterializeFromOlderOrigins549

namespace Yulang.G21OriginalKind535.FixedEffect545
open GeneralDeclarativeI65 (State Model Fits)

def checkPositiveHeadsThenFiniteRows (s : State) (seed : Model)
    (decls : OlderBindingDeclarations) (old : AuthoredAssignment541)
    (oldRows : Nat → Option ResolvedEffectTree)
    (prov : OlderBindingProvenance decls old seed.assignment)
    (rowOK : OlderResolvedRowFrame oldRows old) (oldDepth currentDepth queryDepth : Nat) (q : SourceQuery) :
    Option Answer :=
  if checkOriginalOlderEndpointObstruction s seed old decls oldDepth currentDepth = some true then
    some .noModel
  else
    answerOlderOriginWithoutPayloadTables s seed decls old oldRows prov rowOK oldDepth currentDepth queryDepth q

theorem positive_old_endpoint_obstruction_is_already_an_exact_no_model_answer_without_finite_effect_readiness
    (s : State) (seed : Model) (decls : OlderBindingDeclarations) (old : AuthoredAssignment541)
    (rows : Nat → Option ResolvedEffectTree) (prov : OlderBindingProvenance decls old seed.assignment)
    (rowOK : OlderResolvedRowFrame rows old) (od nd d : Nat) (q : SourceQuery)
    (clash : checkOriginalOlderEndpointObstruction s seed old decls od nd = some true) :
    HasExactOriginalAnswer s seed q
      (checkPositiveHeadsThenFiniteRows s seed decls old rows prov rowOK od nd d q) := by
  have noFit := a_positive_original_source_obstruction_without_a_row_table_excludes_all_actual_original_fits
    s seed old decls prov od nd clash
  refine ⟨?_,?_,?_⟩
  · simp [checkPositiveHeadsThenFiniteRows,clash,noFit]
  · simp only [checkPositiveHeadsThenFiniteRows,clash,ite_eq_left,Option.some.injEq]
    constructor
    · intro h; cases h
    · intro h; exact False.elim (noFit h.1)
  · simp only [checkPositiveHeadsThenFiniteRows,clash,ite_eq_left,Option.some.injEq]
    constructor
    · intro h; cases h
    · rintro ⟨m,fit,_⟩
      exact False.elim (noFit ⟨m,fit⟩)

theorem the_added_positive_lane_preserves_all_other_checked_finite_row_answers
    {s : State} {seed : Model} {decls : OlderBindingDeclarations} {old : AuthoredAssignment541}
    {oldRows : Nat → Option ResolvedEffectTree}
    {prov : OlderBindingProvenance decls old seed.assignment} {rowOK : OlderResolvedRowFrame oldRows old}
    (od nd d : Nat) (q : SourceQuery)
    (notProved : checkOriginalOlderEndpointObstruction s seed old decls od nd ≠ some true) :
    checkPositiveHeadsThenFiniteRows s seed decls old oldRows prov rowOK od nd d q =
      answerOlderOriginWithoutPayloadTables s seed decls old oldRows prov rowOK od nd d q := by
  simp [checkPositiveHeadsThenFiniteRows,notProved]

end Yulang.G21OriginalKind535.FixedEffect545
