import Yulang.I144StructuralProofC693

namespace Yulang.I144.C693.Structural.Controls
open Yulang.I144.C692
open C690.Fragment (Program F)
open C690.Interface (Typed Admissible Valuation)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Boundary Typing)
open Yulang.I143.C679.LetEta (pure comp_refl)
open Yulang.I143.C689
open Yulang.I141.C675 (Resolved)

def bad : Program 1 1 := .ground ⟨[],[],.app (.lit .int) (.lit .unit)⟩

theorem bad_inside : F bad := by decide

theorem bad_actual_rejection : (candidate bad).rejects = true := rfl

theorem bad_never_typed (v : Valuation bad) (out : Computation) : ¬ Typed bad v out := by
  intro h
  obtain ⟨a,b,_,fn,_,_⟩ := (Typing.app_iff _ _ _ _ _).mp h
  have sub := ((Typing.lit_iff _ _ _ _).mp fn).1
  exact (Yulang.I143.C687.EchoControls.scalar_not_arrow .int a b) sub

def bnd : Boundary 1 := .protect 0 .all
def outsideInput : SymbolicEntry.Input 1 := ⟨[],.boundary bnd (.lit .unit)⟩
def outsideTerm : Program 1 1 := .family outsideInput

theorem outside : ¬ F outsideTerm := by decide

def outsideWitness : Computation := (.base .unit,bnd.eval Common.rowEmpty)

theorem outside_typed (v : Valuation outsideTerm) : Typed outsideTerm v outsideWitness :=
  .boundary (.lit (comp_refl (pure (.base .unit)))) (Common.subtype_refl _) (Common.rowLe_refl _)

def baseResidual : C691.Pending outsideTerm := ⟨C690.EntryPoint.original outsideTerm⟩

theorem actual_original_residual :
    candidate outsideTerm =
      .prior (.old (.inherited (.inherited (.inherited (.inherited (.before (.before (.inherited (.deferred baseResidual))))))))) := rfl

theorem outside_exact_residual (v : Valuation outsideTerm) (out : Computation) :
    baseResidual.original.Holds v out ↔ Typed outsideTerm v out :=
  C691.CandidateSafety.kept_residual_exact baseResidual v out

end Yulang.I144.C693.Structural.Controls
