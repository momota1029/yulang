import Yulang.I144SharedParameterC691

/-! The next let readback component: apply a generalized lambda binding
by introducing its *own* fresh argument computation at the call site.
The saved environment is fixed, and no global minimum of the closure is
assumed. This theorem is about independent typing, not actual entry coverage. -/
namespace Yulang.I144.C691.GeneralizedCall
open CommonEffectRecursiveSource (Expr Typing Binding)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)
open Yulang.I141.C675 (Resolved)
open Yulang.I143.C688
open Yulang.I143.C689
open C691.GeneralizedCapture (witness instantiate poly_exact)
open C690.FamilySemantics (le_trans)
open Yulang.I143.C679.LetEta (comp_refl)
variable {table : List (SymbolicCenter.Ref n)} {e : Resolved 1}

theorem lexical_call_exact (q : OpenBody.Packet table (k+1) e) (v : Fin n → Common.Ty)
    (captured : Fin k → Computation) (Γ : List (Binding 1)) (slot : Nat)
    (lookup : Γ[slot]? = some (.poly (.lam e.embed) (OpenBody.bindings captured)))
    (argument : Expr 1) (actual out : Computation)
    (minimum : C690.LetComposition.Minimum (SymbolicTyping.semantics table v) Γ argument actual) :
    Typing (SymbolicTyping.semantics table v) Γ (.app (.var slot) argument) out ↔
      ∃ a, witness q v captured a ∧ Comp.le Common.model actual a ∧
        Comp.le Common.model (q.code.read v (Fin.cases a captured)) out := by
  let S := SymbolicTyping.semantics table v
  constructor
  · intro typed
    obtain ⟨A,B,ef,fn,x,above⟩ := (Typing.app_iff S Γ (.var slot) argument out).mp typed
    obtain ⟨binding,found,valid⟩ := (Typing.var_iff S Γ slot _).mp fn
    have same := Option.some.inj (found.symm.trans lookup)
    subst binding
    obtain ⟨a,can,lower⟩ := (poly_exact q v captured _).mp valid
    have order := (Common.common_arrow_iff _ _ _ _ _ _ _ _).mp lower.1
    exact ⟨a,can,le_trans _ _ _ ((minimum A).mp x) ⟨order.1,order.2.1⟩,
      ⟨Common.subtype_trans order.2.2.1 above.1,fun p h => above.2 p (Or.inr (order.2.2.2 p h))⟩⟩
  · rintro ⟨a,can,fits,above⟩
    let ret := q.code.read v (Fin.cases a captured)
    have fn := Typing.var lookup ((poly_exact q v captured _).mpr ⟨a,can,comp_refl _⟩)
    exact .app (a := a) (b := ret) (ef := Common.rowEmpty) fn ((minimum a).mpr fits)
      ⟨above.1,fun p h => h.elim False.elim (above.2 p)⟩

end Yulang.I144.C691.GeneralizedCall
