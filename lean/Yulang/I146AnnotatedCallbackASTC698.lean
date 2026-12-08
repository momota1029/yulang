import Yulang.I146ClosureLedgerComparisonsC698

/-! Explicit resolved permission regression. Changing the actual AST's
incoming permission to only the declared stop operation keeps the
program, while removing that permission does not. This is a resolved
AST test, not a claim about a Rust elaborator or text printer. -/
namespace Yulang.I146.C698.Shared.Assembly

open Core.PresenceGeneration (Comp)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing)
open Yulang.I146.C698.Shared
open Yulang.I145.C697.Tail.Actual (input target unitCenter)
open Yulang.I144
open C690.Interface (Typed)
open C690.Fragment (Program)
open C695 (Receipt)
open C695.FamilyHandoff (run start authentic_models)
open Yulang.I143.C689
open Yulang.I143.C687
open Common (rowLe rowEmpty)
open CommonSignedRows (commonResidual)

def explicitStop : SymbolicEntry.Input 1 :=
  {input with ast := .lam (.handler (.only [71]) 0
      (.app (.var 0) (.lit .unit)) (.var 0) (.lit .unit))}

theorem only_stop_compatible : Yulang.I145.C696.Structural.CandidateF (Program.family (s := 1) explicitStop) :=
  by decide +kernel

theorem only_stop_typed_exacts (v : Fin 1 → Common.Ty) (out : Computation) :
    Typed (Program.family (s := 1) explicitStop) v out ↔
      ∃ value tail, Comp.le Common.model (saturated [71] (.base .unit,rowEmpty) value .unit tail) out := by
  change Typing [FixedSend.sig 71 (v 0)] []
    (.lam (.handler (.only [71]) 0 (.app (.var 0) (.lit .unit)) (.var 0) (.lit .unit))) out ↔ _
  exact lambda_relay_models _ (.only [71]) 0 (FixedSend.sig 71 (v 0)) rfl rfl
    (fun _ _ => Typing.lit_iff _ _ _ _) _ out

theorem only_stop_same_independent_core_type (v : Fin 1 → Common.Ty) (out : Computation) :
    Typed (Program.family (s := 1) explicitStop) v out ↔
      Typed (Program.family (s := 1) input) v out :=
  (only_stop_typed_exacts v out).trans (actual_callback_typed v out).symm

theorem only_stop_actual_deferred_assembly :
    ∃ (r : Receipt (Program.family (s := 1) explicitStop)) (rd : Readback (Port 1)),
      run explicitStop = .resumed r ∧ start explicitStop = .deferred r.before ∧
      auditedDisplay (Program.family (s := 1) explicitStop) = some rd ∧
      ∀ v out,
        (r.before.Holds v out ↔ ∃ env, rd.Up 1 env out) ∧
        (r.plan.Up v out ↔ ∃ env, rd.Up 1 env out) := by
  obtain ⟨r,resume,first,_⟩ := C695.FamilyHandoff.fixed_family explicitStop
    (Yulang.I145.C696.Structural.candidate_inside_original only_stop_compatible)
  obtain ⟨rd,present,compare⟩ := auto_callback_checked
  refine ⟨r,rd,resume,first,?_ ,fun v out => ?_⟩
  · exact present
  · have receipt := authentic_models explicitStop r resume
    have check := (only_stop_typed_exacts v out).trans (port_quantifiers [71] 0 .unit rd compare 1 out)
    have before := (C690.Rejection.deferred_models r.before v out).trans check
    exact ⟨before,(receipt.2 v out).symm.trans before⟩

def point (key : Nat) (weights : List Int) : Common.Row :=
  fun p => p = (key,weights)

theorem explicit_callback_all_scope_lengths (arity : Nat) :
    Typed (Program.family (s := 1) explicitStop) unitCenter
      (target (point 71 (List.replicate arity 0)) rowEmpty) := by
  apply (only_stop_same_independent_core_type _ _).mpr
  apply (Yulang.I145.C697.Tail.Actual.actual_row_slice _ _).mpr
  rintro p ⟨rfl,no⟩
  exact no ⟨List.mem_cons_self,fun _ h => List.eq_of_mem_replicate h⟩

theorem explicit_callback_nonzero_survives (weight : Int) (tail : List Int) (nz : weight ≠ 0) :
    ¬ Typed (Program.family (s := 1) explicitStop) unitCenter
      (target (point 71 (weight::tail)) rowEmpty) := by
  intro typed
  have removed := (Yulang.I145.C697.Tail.Actual.actual_row_slice _ _).mp
    ((only_stop_same_independent_core_type _ _).mp typed)
  exact removed (71,weight::tail)
    ⟨rfl,protected_not_visible 71 _ weight List.mem_cons_self nz⟩

theorem explicit_callback_wrong_identity_survives (other : Nat) (bad : other ≠ 71) (weights : List Int) :
    ¬ Typed (Program.family (s := 1) explicitStop) unitCenter
      (target (point other weights) rowEmpty) := by
  intro typed
  have removed := (Yulang.I145.C697.Tail.Actual.actual_row_slice _ _).mp
    ((only_stop_same_independent_core_type _ _).mp typed)
  exact removed (other,weights) ⟨rfl,known_key_still_distinct 71 other bad weights⟩

#guard (auditedDisplay (Program.family (s := 1) explicitStop)).isSome
#guard (auditedDisplay (Program.family (s := 1) noPermission)).isNone

end Yulang.I146.C698.Shared.Assembly
