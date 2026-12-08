import Yulang.I146WideScalarReadbackC700

/-! Widening known argument domains is not matching every domain.
This generic call law and the actual Int-for-Bool control audit the
necessary as well as the sufficient side. -/
namespace Yulang.I146.C700.Wide

open Core.PresenceGeneration (Comp)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing Binding Expr SemanticSignature)
open Yulang.I142.C677 (Declarative)
open Yulang.I144.C690.LetComposition (Minimum)
open Yulang.I145.C697.Arrow (readApp fnValue fixed_function evalRows)
open Yulang.I143.C679.PurePairLet (mono_var)
open Common (rowEmpty)

theorem call_needs_inclusion {S : List SemanticSignature} {Γ : List (Binding s)} {f x : Expr s}
    {a d r : Computation} {e : Common.Row}
    (callee : Minimum S Γ f (fnValue d r e)) (arg : Minimum S Γ x a) (out : Computation) :
    Typing S Γ (.app f x) out ↔
      Comp.le Common.model a d ∧ Comp.le Common.model (evalRows e r) out := by
  rw [Typing.app_iff]
  refine Iff.trans (b := readApp (fnValue d r e) a out) ?_ (fixed_function _ _ _ _ _)
  constructor
  · rintro ⟨a,b,e,tf,tx,u⟩
    exact ⟨a,b,e,(callee _).mp tf,(arg _).mp tx,u⟩
  · rintro ⟨a,b,e,tf,tx,u⟩
    exact ⟨a,b,e,(callee _).mpr tf,(arg _).mpr tx,u⟩

theorem erroneous_domain_has_no_type (out : Computation) : ¬ Declarative unsupportedDomain out := by
  let d : Computation := (.base .bool,rowEmpty)
  let a : Computation := (.base .int,rowEmpty)
  let r : Computation := (.base .unit,rowEmpty)
  change ¬ Typing [] [.mono (fnValue d r rowEmpty)] (.app (.var 0) (.lit .int)) out
  intro h
  have F : Minimum (s := 1) [] [.mono (fnValue d r rowEmpty)] (.var 0) (fnValue d r rowEmpty) :=
    fun _ => mono_var (v := fnValue d r rowEmpty) (i := 0) rfl
  have A : Minimum (s := 1) [] [.mono (fnValue d r rowEmpty)] (.lit .int) a :=
    fun o => Typing.lit_iff _ _ _ o
  have bad := (call_needs_inclusion F A out).mp h
  cases (CommonRigidHeadInspection.base_iff _ _).mp bad.1.1

end Yulang.I146.C700.Wide
