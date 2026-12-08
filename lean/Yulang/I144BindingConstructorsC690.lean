import Yulang.I144RecordCompositionC690

/-! General constructor rules for the next compositional compiler.
A lambda retains the admissibility condition on its own computation
parameter. A request retains its local signature instantiation and
does not confuse the declaration's effect with an argument row. -/
namespace Yulang.I144.C690.BindingConstructors
open Common (Ty Row rowEmpty rowJoin rowLe)
open CommonEffectRecursiveSource (Expr Typing Binding SemanticSignature)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)
open Yulang.I143.C679.LetEta (pure comp_refl)
open LetComposition (Minimum)

theorem lambda_scheme (S : List SemanticSignature) (Γ : List (Binding s)) (body : Expr s)
    (allowed : Computation → Prop) (value : Computation → Computation)
    (rules : ∀ a b, Typing S (.mono a :: Γ) body b ↔
      allowed a ∧ Comp.le Common.model (value a) b) (out : Computation) :
    Typing S Γ (.lam body) out ↔
      ∃ a, allowed a ∧ Comp.le Common.model (pure (Comp.arrow Common.model a (value a))) out := by
  constructor
  · intro h
    cases h with
    | lam bodyTyped above =>
      rename_i a b
      obtain ⟨can,sub⟩ := (rules a b).mp bodyTyped
      refine ⟨a,can,⟨Common.subtype_trans ?_ above.1,Common.rowEmpty_le _⟩⟩
      exact (Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr
        ⟨Common.subtype_refl _,Common.rowLe_refl _,sub.1,sub.2⟩
  · rintro ⟨a,can,above⟩
    exact .lam ((rules a (value a)).mpr ⟨can,comp_refl _⟩) above

theorem identity_scheme (S : List SemanticSignature) (Γ : List (Binding s)) (out : Computation) :
    Typing S Γ (.lam (.var 0)) out ↔
      ∃ a : Computation, Comp.le Common.model (pure (Comp.arrow Common.model a a)) out := by
  refine (lambda_scheme S Γ (.var 0) (fun _ => True) id ?_ out).trans ?_
  · intro a b
    have var := Yulang.I143.C679.PurePairLet.mono_var (i := 0)
      (Γ := .mono a :: Γ) (v := a) (out := b) (sig := S) rfl
    exact var.trans ⟨fun h => ⟨trivial,h⟩,And.right⟩
  · exact ⟨fun ⟨a,_,b⟩ => ⟨a,b⟩,fun ⟨a,b⟩ => ⟨a,trivial,b⟩⟩

def requestResult (s : Nat) (d : SemanticSignature) (locals : Fin d.locals → Ty) (arg : Computation) :
    Computation :=
  let algebra := CommonSignedRows.commonAlgebra s
  (d.output locals,rowJoin arg.2 (rowJoin (algebra.head d.key) (RowInference.keysRow algebra d.extra)))

theorem request_scheme (S : List SemanticSignature) (Γ : List (Binding s)) (op : Nat)
    (d : SemanticSignature) (found : S[op]? = some d)
    (arg : Expr s) (min : Computation) (component : Minimum S Γ arg min) (out : Computation) :
    Typing S Γ (.request op arg) out ↔
      ∃ locals : Fin d.locals → Ty, Common.Subtype min.1 (d.input locals) ∧
        Comp.le Common.model (requestResult s d locals min) out := by
  constructor
  · intro h
    cases h with
    | request lookup payload value allowed =>
      obtain rfl := Option.some.inj (lookup.symm.trans found)
      have fitted := (component _).mp payload
      refine ⟨_,fitted.1,⟨value,?_⟩⟩
      exact fun k h => allowed k (h.elim (fun h => .inl (fitted.2 k h)) Or.inr)
  · rintro ⟨locals,allowed,above⟩
    exact .request (locals := locals) found ((component _).mpr ⟨allowed,Common.rowLe_refl _⟩) above.1 above.2

end Yulang.I144.C690.BindingConstructors
