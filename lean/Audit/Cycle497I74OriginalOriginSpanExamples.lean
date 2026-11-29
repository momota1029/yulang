import Yulang.GeneralDeclarativeI65I74OriginalOriginSpans497
import Yulang.GeneralDeclarativeI65I74OriginalWhereFixture497

set_option maxHeartbeats 10000000
namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414.Test497
open Fixture497
open GeneralDeclarativeI65 (Origin)
open GeneralDeclarativeWhere319 (Capture)
open Checker408 (Problem)

def spanCoordinates497 (a : RawWhereSpan494) : List Nat :=
  [a.label,a.root.lower,a.root.center,a.root.upper,a.field.lower,a.field.center,a.field.upper,
    a.tail.lower,a.tail.center,a.tail.upper,a.origins.lower,a.origins.center,a.origins.upper]

theorem origin_span_reader_reconstructs_the_actual_nonconstant_triple497 :
    (originalWhereSpans497 observedSpan).map spanCoordinates497 =
      [[20,0,3,6,1,4,7,2,5,8,0,1,2]] ∧
    (originalWhereSpans497 transitiveSpan).map spanCoordinates497 =
      [[20,0,3,6,1,4,7,2,5,8,0,1,2]] := by
  decide +kernel

def extraOrigins497 : List Origin := spanOrigins ++
  [⟨3,[99],openTerm 20 4 5⟩,⟨3,[100],openTerm 20 4 51⟩,
   ⟨3,[101],openTerm 21 4 5⟩,⟨56,[102],openTerm 20 4 5⟩]
def alternateSpanProblem497 : Problem := (buildSpan spanRows extraOrigins497).get rfl

theorem distinct_source_indices_survive_but_offlabel_or_unwritten_rows_are_not_used497 :
    (rawOriginalOriginSpans497 alternateSpanProblem497).map spanCoordinates497 =
      [[20,0,3,6,1,4,7,2,5,8,0,1,2],
       [20,0,3,6,1,4,7,2,5,8,0,3,2],
       [20,0,3,6,1,4,7,2,51,8,0,4,2]] ∧
    (originalWhereSpans497 alternateSpanProblem497).map spanCoordinates497 =
      [[20,0,3,6,1,4,7,2,5,8,0,1,2],
       [20,0,3,6,1,4,7,2,5,8,0,3,2]] := by
  decide +kernel

theorem original_point_span_needs_no_fabricated_interval_or_extra_origin497 :
    (originalWhereSpans497 ((buildPoint).get rfl)).map spanCoordinates497 =
      [[20,0,0,0,1,1,1,2,2,2,0,0,0]] := by
  decide +kernel

theorem one_center_locator_is_neither_a_span_nor_even_its_int_read497 :
    (rawOriginalOriginSpans497 strProblem.old).map spanCoordinates497 =
      [[20,0,0,0,1,1,1,2,2,2,0,0,0]] ∧
    originalWhereSpans497 strProblem.old = [] := by
  constructor
  · decide +kernel
  · apply List.length_eq_zero_iff.mp
    decide +kernel

#print axioms origin_span_reader_reconstructs_the_actual_nonconstant_triple497
#print axioms distinct_source_indices_survive_but_offlabel_or_unwritten_rows_are_not_used497
#print axioms original_point_span_needs_no_fabricated_interval_or_extra_origin497
#print axioms one_center_locator_is_neither_a_span_nor_even_its_int_read497
end Yulang.GeneralDeclarativeI65.I72.OpenTail414.Test497
