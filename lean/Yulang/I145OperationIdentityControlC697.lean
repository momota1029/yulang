import Yulang.I145PublicLedgerNamesC697

/-! A changed AST declaration reference distinguishes true capture from
same-output-type operations. The existing named handler subtraction must
not use family-centre identity as operation identity. -/
namespace Yulang.I145.C697.OperationControl

open Yulang.I143.C689
open Yulang.I144
open Emitter
open Core.PresenceGeneration
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing Expr)
open Common (rowEmpty rowJoin)
open Yulang.I143.C679.LetEta (pure comp_refl)
open Yulang.I143.C679.PurePairLet (mono_var)
open C690.HandlerComposition (arm_minima)
open Yulang.I143.C687

def source (different : Bool) : SymbolicEntry.Input 1 :=
  ⟨[⟨71,0⟩,⟨72,0⟩],.handler .all 0 (.request (if different then 1 else 0) (.lit .unit))
    (.var 0) (.var 0)⟩

def scope (b : Bool) := C690.Fragment.Program.family (s := 1) (source b)
def opName (b : Bool) : Nat := if b then 72 else 71
def code (b : Bool) : Code 1 :=
  ⟨.union (.var (centerName 0)) (.base .unit),if b then .var (.operation 72) else .empty⟩

theorem actual_operation_reference (b : Bool) :
    Emitter.preview (source b).table (source b).ast = some (code b) := by cases b <;> rfl

theorem no_shared_center_capture (v : Fin 1 → Common.Ty) (fuel : Nat → Computation)
    (c : Bool) (out : Computation) :
    C690.Interface.Typed (scope c) v out ↔ Comp.le Common.model ((code c).eval Common.model (decode v fuel)) out := by
  let S := [FixedSend.sig 71 (v 0),FixedSend.sig 72 (v 0)]
  let x := FixedSend.requested (opName c) (v 0)
  let op := if c then 1 else 0
  have hit : S[op]? = some (FixedSend.sig (opName c) (v 0)) := by cases c <;> rfl
  have action : ∀ out, Typing (scopes := 1) S [] (.request op (.lit .unit)) out ↔ Comp.le Common.model x out := by
    intro y
    constructor
    · intro h
      cases h with
      | request found typed sub row =>
        obtain rfl := Option.some.inj (found.symm.trans hit)
        exact ⟨sub,fun p mem => row p (.inr (.inl mem))⟩
    · intro h
      exact .request (signature := FixedSend.sig (opName c) (v 0))
        (locals := fun _ => .base .unit) (payloadRow := rowEmpty)
        hit (.lit (comp_refl _)) h.1 (fun p e => e.elim False.elim (fun a => a.elim (h.2 p) False.elim))
  have exactHandler := arm_minima S [] .all 0 (FixedSend.sig 71 (v 0)) rfl rfl
    (.request op (.lit .unit)) (.var 0) (.var 0) x (pure (v 0)) out
    (fun _ => pure (.base .unit)) action (fun _ => mono_var (i := 0) rfl)
    (fun _ _ => mono_var (i := 0) rfl)
  change Typing (scopes := 1) S [] (.handler .all 0 (.request op (.lit .unit)) (.var 0) (.var 0)) out ↔ _
  refine exactHandler.trans ?_
  have matched : C690.HandlerComposition.joinArms (FixedSend.sig 71 (v 0)) x (pure (v 0)) (pure (.base .unit)) =
      (code c).eval Common.model (decode v fuel) := by
    apply Prod.ext
    · rfl
    · change rowJoin (CommonSignedRows.commonResidual [71] ((CommonSignedRows.commonAlgebra 1).head (opName c)))
        (rowJoin rowEmpty rowEmpty) = (code c).row.eval Common.model (decode v fuel)
      rw [Yulang.I145.C697.Emitter.join_empty_right rowEmpty,Yulang.I145.C697.Emitter.join_empty_right]
      exact (Named.residual_head [71] 1 (opName c)).trans (by cases c <;> rfl)
  exact ⟨fun h => matched ▸ h (fun _ => .base .unit),fun h _ => matched.symm ▸ h⟩

theorem modified_source_loses_purity (v : Fin 1 → Common.Ty) :
    ¬ C690.Interface.Typed (scope true) v ((code false).eval Common.model (decode v (fun _ => pure .bottom))) := by
  intro h
  have e := (no_shared_center_capture v (fun _ => pure .bottom) true _).mp h
  exact e.2 (Heads.encode 1 72) ⟨_,List.mem_cons_self,rfl⟩

#guard (FiniteAdapter.checkedPreview (source false).table (source false).ast).isSome
#guard (FiniteAdapter.checkedPreview (source true).table (source true).ast).isSome

end Yulang.I145.C697.OperationControl
