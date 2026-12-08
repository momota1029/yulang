import Yulang.I144PositiveCompilerC694

namespace Yulang.I144.C694.Controls
open C690.Fragment (Program F)
open C693.GroundSchema.Plus
open Yulang.I142.C677 (Input Declarative)
open Yulang.I141.C675 (Resolved)

def width := UniformRelayControls.input
def widthProgram : Program 1 1 := .ground width

def badCall : Input 1 := ⟨[],[],.app (.lit .int) (.lit .unit)⟩
def badProgram : Program 1 1 := .ground badCall

theorem width_actual :
    ∃ p, runGround (n := 1) 2 width = .guarded width p := by
  rw [actual_full_view]
  exact UniformRelayControls.actual_plan

theorem width_one_scheme : (runGround (n := 1) 2 width).plans.length = 1 := by
  obtain ⟨p,actual⟩ := width_actual
  rw [actual]
  rfl

theorem bad_is_inside : F badProgram := by decide
theorem bad_not_certified : probe 2 badCall = none := by decide
theorem bad_original_rejection : (runGround (n := 1) 2 badCall).rejects = true := by
  rw [actual_full_view]
  rfl

theorem below_cut_keeps_view :
    runGround (n := 1) 0 width = C693.GroundSchema.Plus.run widthProgram :=
  actual_full_view 0 width

theorem extremal_is_typed : ∃ out, Declarative (ExtremalControls.input 1) out :=
  ⟨_,ExtremalControls.well_typed 1 ()⟩

end Yulang.I144.C694.Controls
