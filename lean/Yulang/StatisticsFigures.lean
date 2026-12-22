import Std

/-! Affine consistency of drawing coordinates and uncertainty envelopes.
These statements cover coordinate arithmetic, not the rendering engine. -/
namespace Yulang.Statistics.Figures

variable {K : Type} [Lean.Grind.CommRing K]

def place (origin span low inverse x : K) :=
  origin + span*((x-low)*inverse)

theorem left (a width lo inv : K) : place a width lo inv lo = a := by
  unfold place
  grind

theorem right (a width lo hi inv : K) (h : (hi-lo)*inv = 1) :
    place a width lo inv hi = a+width := by unfold place; rw [h]; grind

theorem orientedWidth (a width lo inv x y : K) :
    place a width lo inv y - place a width lo inv x = width*((y-x)*inv) := by
  unfold place
  grind

theorem bandCenter (a width lo inv y delta : K) :
    place a width lo inv (y-delta) + place a width lo inv (y+delta) =
    2 * place a width lo inv y := by unfold place; grind

theorem sharedBoundary (a width lo inv start step index : K) :
    place a width lo inv (start+step*index+step) =
    place a width lo inv (start+step*(index+1)) := by unfold place; grind

end Yulang.Statistics.Figures
