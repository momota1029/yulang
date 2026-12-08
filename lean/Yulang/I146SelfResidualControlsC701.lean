import Yulang.I146RetainedTreeLayerC701

namespace Yulang.I146.C701.TreeModel

open Core.PresenceGeneration (Comp)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing)
open Yulang.I141.C675 (Resolved)
open Yulang.I142.C677 (Input Declarative)
open Yulang.I144.C690.Fragment (Program)
open Yulang.I144.C690.Interface (Typed Scheme Outcome)
open Yulang.I144.C690.EntryPoint (original)
open Yulang.I144.C690.Rejection (deferred_models)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port Build base)
open Yulang.I146.C699.Local (localArrow)
open Yulang.I146.C699.Local.Higher (State Val)
open Yulang.I146.C699.Local.ScalarLambda (binder)
open Yulang.I146.C700.Certified
open Yulang.I146.C701.Walk
open Yulang.I145.C697.Arrow (fnValue evalRows)
open Yulang.I144.C690.FamilySemantics (productComp)
open Yulang.I143.C679.LetEta (pure comp_refl)
open Yulang.CommonEffectTypeNormalisation (bottom_subtype)
open Common (rowEmpty)

def mixedTree : Tree := .pair (.call .root) (.call (.lit .int))
def storesSelf : Tree := .pair (.value .root) (.pair (.call .root) (.call .root))

theorem actual_mixed_tree_from_residual :
    ∃ a : Scheme (Program.ground (n := 1) mixedRetained),
      advance dataAndSelf (.ground mixedRetained) (prepare (.ground mixedRetained)) = .returned [a] ∧
      ∀ out, (original (Program.ground (n := 1) mixedRetained)).Holds () out ↔ a.Up () out :=
  actual_prepared_tree_result mixedRetained (n := 1) rfl

theorem actual_body_returning_root_preserves_all_models :
    ∃ r : Readback (Port 1), retainedDisplay (storesSelf.input (s := 1)) = some r ∧
      ∀ out, Declarative (storesSelf.input (s := 1)) out ↔ ∃ ρ, r.Up 1 ρ out :=
  actual_tree_readback_exact storesSelf rfl

def floorRoot : Computation := (.bottom,rowEmpty)
def unitResult : Computation := pure (.base .unit)
def labelledResult : Computation := evalRows floorRoot.2 unitResult

theorem compound_argument_is_actually_typable :
    Declarative compoundRetained (fnValue floorRoot labelledResult rowEmpty) := by
  change Typing [] [] (.lam (.app (.var 0) (.pair (.var 0) (.lit .bool)))) _
  apply Typing.lam (a := floorRoot) (b := labelledResult) _ (comp_refl _)
  let arg := productComp floorRoot (pure (.base .bool))
  apply Typing.app (a := arg) (b := unitResult) (ef := floorRoot.2)
  · exact .var rfl (.mono ⟨bottom_subtype _,Common.rowLe_refl _⟩)
  · exact .pair (.var rfl (.mono (comp_refl _))) (.lit (comp_refl _)) (comp_refl _)
  · exact comp_refl _

theorem unsupported_compound_receives_the_same_actual_residual :
    let i : Program 1 1 := .ground compoundRetained
    advance dataAndSelf i (prepare i) = prepare i ∧
      (original i).Holds () (fnValue floorRoot labelledResult rowEmpty) := by
  dsimp only
  let i : Program 1 1 := .ground compoundRetained
  have h := (deferred_models (original i) () _).mpr compound_argument_is_actually_typable
  exact ⟨(keeping_actual_unhandled_models dataAndSelf i (prepare i) (original i) rfl rfl () _ h).1,h⟩

def aliasBody : Resolved 1 := .app (.lam (.app (.var 1) (.var 0))) (.var 0)

theorem alias_uses_same_generated_request :
    (scan [] (localArrow (n := 1)) retainedCall 4 [.code (.var binder)] aliasBody
      ⟨base,0,[],[],[]⟩).map (fun (_,st) => st.internal.calls) =
    some ((Tree.call .root).calls 0) := rfl

end Yulang.I146.C701.TreeModel
