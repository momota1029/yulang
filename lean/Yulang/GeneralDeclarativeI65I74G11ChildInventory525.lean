import Yulang.GeneralDeclarativeI65I74G11FrameAtlasCatalogue525

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525

open RetainedFull445 (FullProblem)
open ResidualScope508 (PhysicalOriginalFrame509)

/-- This is about the annotation lookup only. It does not make physical
table order or the literal where forest permutable. -/
theorem the_same_original_frame_inventory_gives_the_same_typed_atlas_even_if_enumerated_differently525
    {p : FullProblem} {left right : List (PhysicalOriginalFrame509 p)}
    (same : ∀ f, f ∈ left ↔ f ∈ right) :
    sourceAtlasFromOriginalFrames525 left = sourceAtlasFromOriginalFrames525 right := by
  have entries : ∀ q ord i body, (sourceAtlasFromOriginalFrames525 left).read q ord i body =
      (sourceAtlasFromOriginalFrames525 right).read q ord i body := by
    intro q ord i body
    change left.findSome? _ = right.findSome? _
    have presence : (left.findSome? (fun f => (sourceExplicitAtlas525 f.2.frame).read q ord i body)).isSome =
        (right.findSome? (fun f => (sourceExplicitAtlas525 f.2.frame).read q ord i body)).isSome := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.isSome_findSome?,List.any_eq_true,same]
    cases a : left.findSome? (fun f => (sourceExplicitAtlas525 f.2.frame).read q ord i body) <;>
      cases b : right.findSome? (fun f => (sourceExplicitAtlas525 f.2.frame).read q ord i body) <;>
      simp only [a,b,Option.isSome_some,Option.isSome_none] at presence ⊢
    all_goals first | rfl | contradiction | exact (congrArg some (no_other_typed_plan_can_replace_the_computed_original_syntax_plan525 _ _))
  cases l : sourceAtlasFromOriginalFrames525 left
  cases r : sourceAtlasFromOriginalFrames525 right
  congr
  exact funext fun q => funext fun ord => funext fun i => funext fun body => by simpa only [l,r] using entries q ord i body

end Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525
