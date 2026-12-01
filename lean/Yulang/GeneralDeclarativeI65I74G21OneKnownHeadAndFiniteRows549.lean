import Yulang.GeneralDeclarativeI65I74G21SearchSingleKnownEndpoint549
import Yulang.GeneralDeclarativeI65I74G21CheckedPositiveHeadsAndFiniteRows549

namespace Yulang.G21OriginalKind535.FixedEffect545
open GeneralDeclarativeI65 (State Model Fits)

def answerFromOneKnownHeadOrFiniteRows (s : State) (seed : Model)
    (decls : OlderBindingDeclarations) (old : AuthoredAssignment541)
    (oldRows : Nat → Option ResolvedEffectTree)
    (prov : OlderBindingProvenance decls old seed.assignment)
    (rowOK : OlderResolvedRowFrame oldRows old) (oldDepth currentDepth queryDepth : Nat) (q : SourceQuery) :
    Option Answer :=
  if checkOriginalOneKnownEndpointObstruction s seed old decls oldDepth currentDepth = some true then
    some .noModel
  else
    answerOlderOriginWithoutPayloadTables s seed decls old oldRows prov rowOK oldDepth currentDepth queryDepth q

theorem a_known_one_endpoint_clash_is_an_exact_original_no_model_answer_even_without_the_other_endpoint
    (s : State) (seed : Model) (decls : OlderBindingDeclarations) (old : AuthoredAssignment541)
    (rows : Nat → Option ResolvedEffectTree) (prov : OlderBindingProvenance decls old seed.assignment)
    (rowOK : OlderResolvedRowFrame rows old) (od nd d : Nat) (q : SourceQuery)
    (clash : checkOriginalOneKnownEndpointObstruction s seed old decls od nd = some true) :
    HasExactOriginalAnswer s seed q
      (answerFromOneKnownHeadOrFiniteRows s seed decls old rows prov rowOK od nd d q) := by
  have noFit := checking_either_known_endpoint_finds_only_real_obstructions_in_the_original_visible_views
    s seed old decls prov od nd clash
  refine ⟨?_,?_,?_⟩
  · simp [answerFromOneKnownHeadOrFiniteRows,clash,noFit]
  · simp only [answerFromOneKnownHeadOrFiniteRows,clash,ite_eq_left,Option.some.injEq]
    constructor
    · intro h; cases h
    · intro h; exact False.elim (noFit h.1)
  · simp only [answerFromOneKnownHeadOrFiniteRows,clash,ite_eq_left,Option.some.injEq]
    constructor
    · intro h; cases h
    · rintro ⟨m,fit,_⟩
      exact False.elim (noFit ⟨m,fit⟩)

theorem neither_an_unread_endpoint_nor_matching_endpoints_override_the_original_finite_row_judgment
    {s : State} {seed : Model} {decls : OlderBindingDeclarations} {old : AuthoredAssignment541}
    {oldRows : Nat → Option ResolvedEffectTree}
    {prov : OlderBindingProvenance decls old seed.assignment} {rowOK : OlderResolvedRowFrame oldRows old}
    (od nd d : Nat) (q : SourceQuery)
    (notProved : checkOriginalOneKnownEndpointObstruction s seed old decls od nd ≠ some true) :
    answerFromOneKnownHeadOrFiniteRows s seed decls old oldRows prov rowOK od nd d q =
      answerOlderOriginWithoutPayloadTables s seed decls old oldRows prov rowOK od nd d q := by
  simp [answerFromOneKnownHeadOrFiniteRows,notProved]

end Yulang.G21OriginalKind535.FixedEffect545
