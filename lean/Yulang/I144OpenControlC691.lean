import Yulang.I144RemainingBoundaryC691

/-! Actual returns for a public-shape projection/branch beneath a lexical
binder, and a top-level effectful let. These are tests, not recognizers. -/
namespace Yulang.I144.C691.OpenControl
open C690.Fragment (Program F)
open C690.Interface (Typed)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing)
open Core.PresenceGeneration (Comp)
open Yulang.I141.C675 (Resolved)
open Yulang.I143.C689
open Yulang.I143.C679.LetEta (pure comp_refl)
open C690.ValuationObstruction (positive negative applied)
open C691.BinderControls (tbl sendAST boolean)

def beneath : Resolved 1 :=
  .field 7 (.record 7 (.branch (.var 0) (.lit .int) (.app sendAST (.var 0))) .emptyRecord)

def input : SymbolicEntry.Input 1 := ⟨tbl,.lam beneath⟩
def program : Program 1 1 := .family input
def beneathPacket : OpenBody.Packet tbl 1 beneath := (OpenBody.compile tbl 1 beneath).get (by rfl)
def beneathPlan : BoundLambda.Plan input.table input.ast := .bound _ beneathPacket

theorem actual_open_record : BoundLambda.candidate program = .plan input beneathPlan := rfl

theorem open_record_principal :
    ∃ p ∈ (BoundLambda.candidate program).results, ∀ v out, Typed program v out ↔ p.Up v out := by
  rw [actual_open_record]
  exact ⟨_,List.mem_singleton_self _,BoundLambda.exact_scheme _ _⟩

theorem bound_record_fits : beneathPacket.code.Holds positive (BoundLambda.env boolean) :=
  ⟨⟨⟨⟨trivial,Common.subtype_refl _⟩,trivial,trivial,comp_refl _⟩,
      trivial,Common.exactEmpty_below_width⟩,⟨_,rfl⟩⟩

theorem actual_open_record_has_type : ∃ out, Typed program positive out := by
  let a := BoundLambda.Plan.scheme (s := 1) input beneathPlan
  let param : a.Params positive := ⟨boolean,bound_record_fits⟩
  exact ⟨a.instantiate positive param,a.sound positive param⟩

def topLet : Resolved 1 := .letE applied (.pair (.var 0) (.var 0))
def topInput : SymbolicEntry.Input 1 := ⟨tbl,topLet⟩
def topProg : Program 1 1 := .family topInput

def topPacket : OpenBody.Packet tbl 0 topLet := (OpenBody.compile tbl 0 topLet).get (by rfl)
def topPlan : BoundLambda.Plan topInput.table topInput.ast := .root _ topPacket

theorem top_let_actual : BoundLambda.candidate topProg = .plan topInput topPlan := rfl

theorem top_let_principal :
    ∃ p ∈ (BoundLambda.candidate topProg).results, ∀ v out, Typed topProg v out ↔ p.Up v out := by
  rw [top_let_actual]
  exact ⟨_,List.mem_singleton_self _,BoundLambda.exact_scheme _ _⟩

theorem top_positive : ∃ out, Typed topProg positive out := by
  refine ⟨topPacket.code.read positive BoundLambda.emptyEnv,(topPacket.exact positive BoundLambda.emptyEnv _).mpr ?_⟩
  exact ⟨⟨⟨trivial,comp_refl _⟩,trivial,trivial⟩,comp_refl _⟩

theorem top_negative (out : Computation) : ¬ Typed topProg negative out := by
  intro t
  have got := ((topPacket.exact negative BoundLambda.emptyEnv out).mp t).1
  have contra : Common.Subtype (.base .bool) (.base .int) := got.1.2.1
  exact (by decide : Inference.Base.bool ≠ .int) ((BaseOrder.base_iff _ _).mp contra)

end Yulang.I144.C691.OpenControl
