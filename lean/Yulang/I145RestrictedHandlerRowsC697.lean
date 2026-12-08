import Yulang.I145ActionTighteningC697

/-! Exact handler-model refactoring on the proposed action scope. The
declarative Typing definition is unchanged: arbitrary widening is kept,
while a found derivation is narrowed only at the evaluated action. The
resulting subtraction is represented by the existing raw name, with
all other typing and local quantifier obligations intact. -/
namespace Yulang.I145.C697.ActionScope

open Yulang.I144.C690
open Yulang.I141.C675 (Resolved)
open CommonEffectRecursiveSource (Expr Typing Binding SemanticSignature)
open CommonEffectRequestGeneration (Computation Permission)
open Yulang.I143.C679.LetEta (pure)
open Common CommonSignedRows
open Tail (fixedArity finite_name_exact)
open HandlerComposition (returns operation joinArms return_transport operation_transport residual_mono)

def HandlerFormula (S : List SemanticSignature) (Γ : List (Binding s)) (p : Permission)
    (op : Nat) (action ret arm : Expr s) (out : Computation) : Prop :=
  ∃ (d : SemanticSignature), S[op]? = some d ∧ p.allows d.key = true ∧
    ∃ a b : Computation, Typing S Γ action a ∧ fixedArity s a.2 ∧
      Typing S (returns Γ a) ret b ∧
      rowLe a.2 (rowJoin ((commonAlgebra s).head d.key) out.2) ∧
      rowLe b.2 out.2 ∧
      ∀ locals, ∃ c, Typing S (operation Γ d locals a) arm c ∧
        Common.Subtype (.union b.1 c.1) out.1 ∧ rowLe c.2 out.2

theorem actual_handler_equiv_guarded (S : List SemanticSignature)
    (Γ : List (Binding s)) (flags : List Bool) (env : envOK s flags Γ)
    (p : Permission) (op : Nat) (body : Resolved s) (ret arm : Expr s)
    (bound : bounded flags body = true) (out : Computation) :
    Typing S Γ (.handler p op body.embed ret arm) out ↔
      HandlerFormula S Γ p op body.embed ret arm out := by
  rw [Typing.handler_iff]
  constructor
  · rintro ⟨d,lookup,allowed,a,b,action,returned0,operates⟩
    obtain ⟨r,rank,weaker,ta⟩ := tighten S body flags Γ a env bound action
    let new : Computation := (a.1,r)
    have compare : Core.PresenceGeneration.Comp.le Common.model new a :=
      ⟨Common.subtype_refl _,weaker⟩
    have returned := CaptureTransport.typing_refines returned0 (return_transport Γ new a compare)
    obtain ⟨c,someArm,values,rows⟩ := operates (fun _ => .base .unit)
    have tail : rowLe (commonResidual [d.key] r) out.2 :=
      fun i h => rows i (.inl (residual_mono _ _ _ weaker i h))
    have express := (finite_name_exact s d.key r out.2 rank).mp tail
    refine ⟨d,lookup,allowed,new,b,ta,rank,returned,express,fun i h => rows i (.inr (.inl h)),?_⟩
    intro locals
    obtain ⟨result,original,selected,resultRows⟩ := operates locals
    exact ⟨result,CaptureTransport.typing_refines original (operation_transport Γ d locals new a compare),
      selected,fun i h => resultRows i (.inr (.inr h))⟩
  · rintro ⟨d,lookup,allowed,a,b,action,rank,returned,adds,retRows,arms⟩
    have remain := (finite_name_exact s d.key a.2 out.2 rank).mpr adds
    refine ⟨d,lookup,allowed,a,b,action,returned,?_⟩
    intro locals
    obtain ⟨c,actual,values,armRows⟩ := arms locals
    exact ⟨c,actual,values,fun i h => h.elim (remain i) (fun inner => inner.elim (retRows i) (armRows i))⟩

/-- The same transformation applies to the exact generic semantic packet;
it keeps the guard and every parameter of the action witness. -/
theorem actual_packet_for_tight_handler {S : List (Yulang.I144.C693.GenericFamily.Decl n)}
    {Γ : Yulang.I144.C693.GenericFamily.Decoder n s E} {p : Permission} {op : Nat}
    {a : Resolved s} {b c : Expr s}
    (packet : Yulang.I144.C693.GenericFamily.Packet S E Γ (.handler p op a.embed b c))
    (flags : List Bool) (v : Fin n → Common.Ty) (e : E) (out : Computation)
    (env : envOK s flags (Γ v e)) (boundedAction : bounded flags a = true) :
    (∃ w, packet.check v e w ∧ Core.PresenceGeneration.Comp.le Common.model (packet.read v e w) out) ↔
      HandlerFormula (Yulang.I144.C693.GenericFamily.semantics S v) (Γ v e) p op a.embed b c out :=
  (packet.exact v e out).symm.trans (actual_handler_equiv_guarded _ _ _ env _ _ _ _ _ boundedAction _)

end Yulang.I145.C697.ActionScope
