import Yulang.I143SymbolicGroundLink688

/-! The fixed source fragment's raw formula looks up only its selected
declaration. Adding ambient family instances or changing the resolved
index leaves the actual solver input and outcome unchanged once that
lookup is authenticated. This is an executable equality, not merely an
equality of declarative result sets. -/
namespace Yulang.I143.C688.GroundTableInvariance
open Yulang.I143.C687
open FiniteGroundFamilies
open Yulang.I142.C677 (Input raw infer syntaxContext)
open Yulang.I141.C675 (Resolved)
open CommonEffectRecursiveSource (Expr)
open CommonEffectRecursiveGeneration (generate decl₂ decl₃)
open CommonEffectDeclarationInterpretation (renameAll)
open CommonEffectRequestGeneration (Declarations Declaration)

theorem ground_raw (v : Fin n → Yulang.Inference.Base) (refs : List (SymbolicCenter.Ref n))
    (live : SymbolicCenter.Ref n) (p : live ∈ refs) :
    raw (groundInput v refs live) =
      raw (FixedSend.input (specialise v live).key (.base (v live.center))) := by
  have h := resolve_exact v refs live p
  simp [raw,groundInput,sourceBody,FixedSend.input,syntaxContext,Resolved.embed,
    generate,decl₂,renameAll,List.getElem?_map,h,Class.operation,FixedSend.operation]
  rfl

theorem singleton_admissible (key : Nat) (b : Yulang.Inference.Base) :
    (FixedSend.input key (.base b)).Admissible := by
  cases b <;> exact ⟨rfl,by simp [FixedSend.input,FixedSend.operation]⟩

theorem actual_infer_same (v : Fin n → Yulang.Inference.Base) (refs : List (SymbolicCenter.Ref n))
    (live : SymbolicCenter.Ref n) (p : live ∈ refs) :
    infer (groundInput v refs live) =
      infer (FixedSend.input (specialise v live).key (.base (v live.center))) := by
  have a := ground_admissible v refs live
  have b := singleton_admissible (specialise v live).key (v live.center)
  have ha := a.1
  have hb := a.2
  have hc := b.1
  have hd := b.2
  simp only [infer,ha,hb,hc,hd,ite_true,ground_raw v refs live p]

theorem direct_gate_same (v : Fin n → Yulang.Inference.Base) (refs : List (SymbolicCenter.Ref n))
    (live : SymbolicCenter.Ref n) (p : live ∈ refs) :
    DirectReceipt.checked (groundInput v refs live) =
      DirectReceipt.checked (FixedSend.input (specialise v live).key (.base (v live.center))) := by
  simp only [DirectReceipt.checked,DirectReceipt.clauses?,DirectReceipt.initial,DirectReceipt.second,
    ground_raw v refs live p]

theorem project_infer_same (s : SymbolicSend.Source n) (receipt : SymbolicSend.Scheme n)
    (chosen : SymbolicSend.compile s = some receipt) (v : Fin n → Yulang.Inference.Base)
    (outer : List (SymbolicCenter.Ref n)) (i : Input 1)
    (h : SymbolicGroundLink.project s outer v = some i) :
    infer i = infer (FixedSend.input (specialise v receipt.request).key (.base (v receipt.request.center))) := by
  have eq := Option.some.inj ((SymbolicGroundLink.project_shape s receipt chosen outer v).symm.trans h)
  subst i
  exact actual_infer_same v (SymbolicGroundLink.menu s outer) receipt.request
    (SymbolicGroundLink.lookup_references_present s receipt chosen outer)

theorem reorder_infer_same (s : SymbolicSend.Source n) (receipt : SymbolicSend.Scheme n)
    (chosen : SymbolicSend.compile s = some receipt) (v : Fin n → Yulang.Inference.Base)
    (first second : List (SymbolicCenter.Ref n)) (x y : Input 1)
    (a : SymbolicGroundLink.project s first v = some x)
    (b : SymbolicGroundLink.project s second v = some y) : infer x = infer y :=
  (project_infer_same s receipt chosen v first x a).trans (project_infer_same s receipt chosen v second y b).symm

end Yulang.I143.C688.GroundTableInvariance
