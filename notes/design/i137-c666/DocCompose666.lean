import DashOwner666
import DocJudge666

namespace Dots.I137.C666
open DashOwner

/-- The expression caller asks the canonical judge at relative offset 0.
Its approval is still ineffective unless the actual measured indentation
and the independently declared owner support the canonical branch. -/
def withJudge (c : Context) (source : List Char) : Context :=
  { c with judgeAccepts := (DocJudge.full source 0 (.lineStart c.baseline)).isSome }

theorem inline_field_independent_of_canonical_judge (c : Context) (s : List Char) :
    inlineDoc (withJudge c s) s = inlineDoc c s := rfl

theorem triple_document_exact (c : Context) (suffix : List Char)
    (noFourth : ∀ ch, suffix.head? = some ch → ch ≠ '-') :
    documentMarker (withJudge c ('-'::'-'::'-'::suffix)) ('-'::'-'::'-'::suffix)=true ↔
      c.admitsDoc = true ∧ c.indent = some c.baseline ∧ DocJudge.strictOpenSuffix suffix = true := by
  have f := DocJudge.full_three_only_with_strict_suffix suffix 0 (.lineStart c.baseline) noFourth
  by_cases h : DocJudge.strictOpenSuffix suffix = true <;>
    simp [documentMarker,withJudge,triple_not_inline,canonicalDoc,f,DocJudge.isStart,h]

theorem invalid_triple_goes_to_ordinary_dash (c : Context) (suffix : List Char)
    (noFourth : ∀ ch, suffix.head? = some ch → ch ≠ '-')
    (bad : DocJudge.strictOpenSuffix suffix = false) :
    ordinaryDash (withJudge c ('-'::'-'::'-'::suffix)) ('-'::'-'::'-'::suffix) = true := by
  have f := DocJudge.full_three_only_with_strict_suffix suffix 0 (.lineStart c.baseline) noFourth
  simp [ordinaryDash, double, documentMarker, withJudge, triple_not_inline,
    canonicalDoc,f,DocJudge.isStart,bad]

#print axioms inline_field_independent_of_canonical_judge
#print axioms triple_document_exact
#print axioms invalid_triple_goes_to_ordinary_dash

end Dots.I137.C666
