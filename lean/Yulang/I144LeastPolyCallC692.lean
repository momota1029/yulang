import Yulang.I144GeneralizedCallC691

/-! Fresh at each use does not mean guessing a parameter. If the actual
argument has a least computation, reflection through lexical refinement
reduces the existential choice to precisely that computation. -/
namespace Yulang.I144.C692
open C690.FamilySemantics (le_trans)
open C691.GeneralizedCapture (witness)
open C691.ScopeSupport (bounded closed_env transport Agree)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Expr Typing Binding)
open Core.PresenceGeneration (Comp)
open Yulang.I141.C675 (Resolved)
open Yulang.I143.C688
open Yulang.I143.C689
open Yulang.I143.C679.LetEta (comp_refl)
variable {table : List (SymbolicCenter.Ref n)} {e : Resolved 1}

def argumentEnv (a : Computation) (cap : Fin k → Computation) : Fin (k+1) → Computation :=
  Fin.cases a cap

theorem specializes_body (q : C691.OpenBody.Packet table (k+1) e) (v : Fin n → Common.Ty)
    (cap : Fin k → Computation) (low high : Computation) (fit : Comp.le Common.model low high)
    (ready : witness q v cap high) :
    witness q v cap low ∧
      Comp.le Common.model (q.code.read v (argumentEnv low cap)) (q.code.read v (argumentEnv high cap)) := by
  let out := q.code.read v (argumentEnv high cap)
  have original := (q.exact v (argumentEnv high cap) out).mpr ⟨ready,comp_refl _⟩
  have hi : C691.OpenBody.bindings (argumentEnv high cap) = .mono high :: C691.OpenBody.bindings cap :=
    C691.OpenBody.bindings_push _ _
  have lo : C691.OpenBody.bindings (argumentEnv low cap) = .mono low :: C691.OpenBody.bindings cap :=
    C691.OpenBody.bindings_push _ _
  rw [hi] at original
  have next := C690.CaptureTransport.typing_refines original
    (.cons (.mono fit) (C690.CaptureTransport.Env.same (C691.OpenBody.bindings cap)))
  rw [← lo] at next
  exact (q.exact v (argumentEnv low cap) out).mp next

theorem lexical_call_least (q : C691.OpenBody.Packet table (k+1) e)
    (v : Fin n → Common.Ty) (cap : Fin k → Computation) (Γ : List (Binding 1)) (slot : Nat)
    (lookup : Γ[slot]? = some (.poly (.lam e.embed) (C691.OpenBody.bindings cap)))
    (argument : Expr 1) (actual out : Computation)
    (minimum : C690.LetComposition.Minimum (SymbolicTyping.semantics table v) Γ argument actual) :
    Typing (SymbolicTyping.semantics table v) Γ (.app (.var slot) argument) out ↔
      witness q v cap actual ∧ Comp.le Common.model (q.code.read v (argumentEnv actual cap)) out := by
  rw [C691.GeneralizedCall.lexical_call_exact q v cap Γ slot lookup argument actual out minimum]
  constructor
  · rintro ⟨a,ready,fit,bound⟩
    obtain ⟨holds,low⟩ := specializes_body q v cap actual a fit ready
    exact ⟨holds,le_trans _ _ _ low bound⟩
  · rintro ⟨fits,up⟩
    exact ⟨actual,fits,comp_refl _,up⟩

end Yulang.I144.C692
