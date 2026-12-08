import Yulang.I146HigherPayloadLayerC701
import Yulang.I146BatchCommonReadbackC701

/-! The certified subfragments are deliberately not the final exterior.
An outward call by the retained parameter, under the inner lambda, is
still a concrete live boundary for the new unified scoped walk. -/
namespace Yulang.I146.C701.Boundary

open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing)
open Yulang.I142.C677 (Input Declarative)
open Yulang.I144.C690.Fragment (Program)
open Yulang.I144.C690.EntryPoint (original)
open Yulang.I144.C690.Rejection (deferred_models)
open Yulang.I145.C696.Structural (CandidateF)
open Yulang.I146.C698.Shared.Assembly (Port)
open Yulang.I146.C700.Certified
open Yulang.I146.C701.Signed.Higher (signedReadback knownSlices)
open Yulang.I145.C697.Arrow (fnValue evalRows)
open Yulang.I143.C679.LetEta (pure comp_refl)
open Yulang.CommonEffectTypeNormalisation (bottom_subtype)
open Common (rowEmpty)

def outwardCapture : Input 1 :=
  ⟨[],[],.lam (.app (.var 0) (.lam (.app (.var 1) (.var 0))))⟩

def bot : Computation := (.bottom,rowEmpty)
def unitIn : Computation := pure (.base .unit)
def closureOut : Computation := fnValue unitIn (evalRows bot.2 unitIn) rowEmpty
def result : Computation := fnValue bot (evalRows bot.2 unitIn) rowEmpty

theorem source_outward_capture_is_typed : Declarative outwardCapture result := by
  change Typing [] [] (.lam (.app (.var 0) (.lam (.app (.var 1) (.var 0))))) _
  apply Typing.lam (a := bot) (b := evalRows bot.2 unitIn) _ (comp_refl _)
  apply Typing.app (a := closureOut) (b := unitIn) (ef := bot.2)
  · exact .var rfl (.mono ⟨bottom_subtype _,Common.rowLe_refl _⟩)
  · refine .lam (a := unitIn) (b := evalRows bot.2 unitIn) ?_ (comp_refl _)
    exact .app (a := unitIn) (b := unitIn) (ef := bot.2)
      (.var rfl (.mono ⟨bottom_subtype _,Common.rowLe_refl _⟩))
      (.var rfl (.mono (comp_refl _))) (comp_refl _)
  · exact comp_refl _

theorem actual_outward_capture_does_not_join_yet :
    CandidateF (Program.ground (n := 1) outwardCapture) ∧
      signedReadback (n := 1) outwardCapture = none ∧
      knownSlices.test (Program.ground (n := 1) outwardCapture) = false :=
  ⟨by decide +kernel,rfl,rfl⟩

theorem outward_capture_keeps_original_residual :
    let p : Program 1 1 := .ground outwardCapture
    advance knownSlices p (prepare p) = prepare p ∧ (original p).Holds () result := by
  let p : Program 1 1 := .ground outwardCapture
  have valid := (deferred_models (original p) () _).mpr source_outward_capture_is_typed
  exact ⟨(keeping_actual_unhandled_models knownSlices p (prepare p) (original p) rfl rfl () _ valid).1,valid⟩

end Yulang.I146.C701.Boundary
