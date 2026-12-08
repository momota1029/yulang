import Yulang.I144PolyCreationC692

namespace Yulang.I144.C692.PolyControls
set_option maxHeartbeats 3300000
set_option maxRecDepth 15000
open C691
open C690.Fragment (Program F)
open C690.Interface (Typed Admissible)
open C690.ValuationObstruction (positive negative positive_typed)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing Binding)
open Core.PresenceGeneration (Comp)
open Yulang.I141.C675 (Resolved)
open Yulang.I143.C689
open Yulang.I143.C679.LetEta (pure comp_refl)

abbrev tbl := C691.BinderControls.tbl
abbrev identity := C691.RemainingBoundary.identity
abbrev sendAST := C691.BinderControls.sendAST
abbrev integer := C691.BinderControls.integer
abbrev boolean := C691.BinderControls.boolean

def formerInput := C691.RemainingBoundary.input
abbrev former := C691.RemainingBoundary.program

def formerPlan : Outer.Plan formerInput.table formerInput.ast :=
  (Outer.compile formerInput.table formerInput.ast).get (by rfl)

theorem former_is_actual : Outer.run former = .symbolic formerInput formerPlan := rfl

theorem former_has_principal :
    ∃ a ∈ (Outer.run former).results, ∀ v out, Typed former v out ↔ a.Up v out :=
  Outer.actual_principal formerInput formerPlan former_is_actual

theorem former_has_actual_model :
    ∃ a ∈ (Outer.run former).results, ∃ out, a.Up positive out := by
  obtain ⟨out,typed⟩ := C691.RemainingBoundary.source_positive
  exact ⟨_,List.mem_singleton_self _,out,(Outer.plan_exact formerInput formerPlan positive out).mp typed⟩

def applyLocal (value : Inference.Base) : Resolved 1 := .app (.var 0) (.lit value)
def capturedRhs : Resolved 1 := .pair (.var 0) (.var 1)
def sameCaptureBody : Resolved 1 := .letE (.lam capturedRhs)
  (.pair (.pair (applyLocal .int) (applyLocal .bool)) (.app sendAST (.lit .bool)))
def captureInput : SymbolicEntry.Input 1 := ⟨tbl,.lam sameCaptureBody⟩
def captureProgram : Program 1 1 := .family captureInput
def captureBody : PolyLet.Packet tbl 1 sameCaptureBody := (PolyLet.compile tbl 1 sameCaptureBody).get (by rfl)

theorem actual_capture :
    Outer.run captureProgram = .symbolic captureInput (.lambda sameCaptureBody captureBody) := rfl

theorem capture_value_rows (v : Fin 1 → Common.Ty) (shared : Computation) :
    ∃ returnComp, captureBody.code.read v (BoundLambda.env shared) =
      C690.FamilySemantics.productComp
        (C690.FamilySemantics.productComp
          (C690.FamilySemantics.productComp integer shared)
          (C690.FamilySemantics.productComp boolean shared)) returnComp := ⟨_,rfl⟩

theorem capture_valid (shared : Computation) :
    captureBody.code.Holds positive (BoundLambda.env shared) :=
  ⟨⟨leastComputation,trivial,trivial⟩,
    ⟨⟨trivial,trivial,trivial⟩,trivial,trivial,trivial⟩,trivial,comp_refl _⟩

def inputAt (b : Inference.Base) : SymbolicEntry.Input 1 :=
  ⟨tbl,.letE (.lam (.app sendAST (.var 0))) (applyLocal b)⟩
def programAt (b : Inference.Base) : Program 1 1 := .family (inputAt b)
def boundAt (b : Inference.Base) : PolyLet.Packet tbl 0 (inputAt b).ast :=
  (PolyLet.compile tbl 0 (inputAt b).ast).get (by cases b <;> rfl)
def planAt (b : Inference.Base) : Outer.Plan (inputAt b).table (inputAt b).ast :=
  .root _ (boundAt b)

theorem root_actual (b : Inference.Base) : Outer.run (programAt b) = .symbolic (inputAt b) (planAt b) := by
  cases b <;> rfl

theorem int_fits_at_int : ∃ out, Typed (programAt .int) negative out := by
  refine ⟨(boundAt .int).code.read negative BoundLambda.emptyEnv,
    ((boundAt .int).exact negative BoundLambda.emptyEnv _).mpr ⟨?_,comp_refl _⟩⟩
  exact ⟨⟨leastComputation,trivial,least_below _⟩,trivial,trivial,comp_refl _⟩

theorem int_fails_at_bool (out : Computation) : ¬ Typed (programAt .int) positive out := by
  intro h
  have valid := (((boundAt .int).exact positive BoundLambda.emptyEnv out).mp h).1
  have impossible : Common.Subtype (.base .int) (.base .bool) := valid.2.2.2.1
  exact (by decide : Inference.Base.int ≠ .bool) ((BaseOrder.base_iff _ _).mp impossible)

theorem no_global_reject : (Outer.run (programAt .int)).isRejected = false := rfl

def escapingBody : Resolved 1 := .letE identity (.pair (.var 0) (.app sendAST (.var 1)))
def escapingInput : SymbolicEntry.Input 1 := ⟨tbl,.lam escapingBody⟩
def escaping : Program 1 1 := .family escapingInput

theorem escaping_typed : ∃ out, Typed escaping positive out := by
  let S := SymbolicTyping.semantics tbl positive
  let Γ : List (Binding 1) := [.mono boolean]
  let Delta := .poly identity.embed Γ :: Γ
  obtain ⟨A,B,ef,callee,arg,upper⟩ := (Typing.app_iff S [] sendAST.embed (.lit .bool) _).mp positive_typed
  have fromMono : Typing S Delta (.var 1) A :=
    .var rfl (.mono ((Typing.lit_iff _ _ _ _).mp arg))
  have sendTyped : Typing S Delta (.app sendAST.embed (.var 1)) C690.ValuationObstruction.result :=
    .app (C690.CaptureTransport.closed_weakening callee Delta) fromMono upper
  have identityTyped := C691.RemainingBoundary.identity_at (S := S) (Γ := Γ) boolean
  have returnedIdentity : Typing S Delta (.var 0) (pure (Comp.arrow Common.model boolean boolean)) :=
    .var rfl (.poly identityTyped (Common.rowEmpty_le _))
  exact ⟨_,.lam (a := boolean) (.letValue rfl identityTyped (.pair returnedIdentity sendTyped (comp_refl _))) (comp_refl _)⟩

theorem escaping_retained : Outer.run escaping =
    .inherited (.before (.before (.inherited (.deferred ⟨.family escapingInput⟩)))) := rfl

theorem escaping_in_F : F escaping := by decide
theorem escaping_admissible : Admissible escaping := C690.ValuationObstruction.program_admissible

theorem fixed_exact_refuted : ¬ Outer.FixedExactC692 := by
  intro all
  obtain ⟨c,t⟩ := escaping_typed
  obtain ⟨a,mem,_⟩ := (all escaping escaping_admissible escaping_in_F positive c).mp t
  rw [escaping_retained] at mem
  exact List.not_mem_nil mem

theorem fixed_principal_refuted : ¬ Outer.FixedPrincipalC692 := by
  intro all
  obtain ⟨out,t⟩ := escaping_typed
  obtain ⟨a,mem,_⟩ := all escaping escaping_admissible escaping_in_F ⟨positive,out,t⟩
  rw [escaping_retained] at mem
  exact List.not_mem_nil mem

end Yulang.I144.C692.PolyControls
