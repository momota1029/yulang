import Yulang.I144ProjectedPendingC691

/-! A computation bound by let is evaluated before the pure variable use.
Passing the noisy computation directly is rejected by the call obligation;
evaluating it in a let accepts the body and retains the original effect. -/
namespace Yulang.I144.C691.LetRowControl
open C690.Fragment (Program)
open C690.Interface (Typed)
open CommonEffectRequestGeneration (Computation)
open Yulang.I141.C675 (Resolved)
open Yulang.I143.C689
open Yulang.I143.C679.LetEta (comp_refl)
open C691.BinderControls (tbl sendAST noisy)
open C690.ValuationObstruction (positive)

def evaluateThenPass : Resolved 1 :=
  .letE (.var 0) (.app sendAST (.var 0))

def input : SymbolicEntry.Input 1 := ⟨tbl,.lam evaluateThenPass⟩
def program : Program 1 1 := .family input
def body : OpenBody.Packet tbl 1 evaluateThenPass :=
  (OpenBody.compile tbl 1 evaluateThenPass).get (by rfl)
def plan : BoundLambda.Plan input.table input.ast := .bound _ body

theorem actual_let_plan : BoundLambda.candidate program = .plan input plan := rfl

theorem parameter_can_run_after_let : body.code.Holds positive (BoundLambda.env noisy) :=
  ⟨trivial,trivial,comp_refl _⟩

theorem external_row_is_not_discarded :
    (body.code.read positive (BoundLambda.env noisy)).2 (99,[0]) :=
  Or.inl ⟨Directed.raw (n := 1) _,List.mem_cons_self,rfl⟩

theorem imported_call_row_is_not_discarded :
    (body.code.read positive (BoundLambda.env noisy)).2 (71,[0]) :=
  Or.inr (Or.inr ⟨Directed.raw (n := 1) _,List.mem_cons_self,rfl⟩)

theorem actual_scheme_accepts_the_parameter :
    ∃ out, Typed program positive out := by
  let a := BoundLambda.Plan.scheme (s := 1) input plan
  let param : a.Params positive := ⟨noisy,parameter_can_run_after_let⟩
  exact ⟨a.instantiate positive param,a.sound positive param⟩

theorem actual_scheme_principal :
    ∃ p ∈ (BoundLambda.candidate program).results, ∀ v out, Typed program v out ↔ p.Up v out := by
  rw [actual_let_plan]
  exact ⟨_,List.mem_singleton_self _,BoundLambda.exact_scheme _ _⟩

end Yulang.I144.C691.LetRowControl
