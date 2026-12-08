import Yulang.I147ScalarArmAvailabilityC704
import Yulang.I147SourceScopedChoiceC704

/-! The actual scalar draft and public checker succeed throughout
the already frozen syntactic subfragment. The proof does not use
the final frozen propositions or widen the gate. -/
namespace Yulang.I147.C704.ScalarProof

open CommonEffectRequestGeneration (Declarations Declaration Permission)
open Yulang.I141.C675 (Resolved)
open Yulang.I142.C677 (Input)
open Yulang.I145.C696.Readback (codeSlots)
open Yulang.I145.C697.Surface (checkTy)
open Yulang.I146.C698.Shared (Name checked)
open Yulang.I146.C698.Shared.Assembly (Port Draft)
open Yulang.I146.C698.Shared.Assembly.Ground
open Yulang.I146.C698.Shared.IR (fromRowTerm render)

theorem a_valid_arm_does_not_mention_the_local_payload_port
    (a : Code n) (v : Valid a) (slot : Nat) :
    (codeSlots a).contains (.param (.site slot)) = false := by
  apply Bool.eq_false_iff.mpr
  intro bad
  exact every_name_in_valid_code_is_raw v _ (List.contains_iff_mem.mp bad)

theorem valid_ground_handler_code_is_actually_emitted
    (ds : Declarations Empty) (env : List (Code n)) (d : Declaration Empty)
    (perm : Permission) (op : Nat) (action arm : Resolved s)
    (declared : ds[op]? = some d) (allow : perm.allows d.key = true)
    (goodEnv : ∀ x ∈ env, Valid x)
    (actionSyntax : scalarAction ds env.length action = true)
    (armSyntax : armSource arm = true) (dSyntax : handlerDeclaration d arm = true) :
    ∃ o : Code n, compile ds env (.handler perm op action (.var 0) arm) 0 = some (o,1) ∧ Valid o := by
  obtain ⟨a,performed,aGood⟩ := scalar_action_compiles_while_preserving_all_certified_raw_names
    ds env goodEnv action 0 actionSyntax
  obtain ⟨payload,resume,o,ports,ran,oGood⟩ := every_selected_operation_arm_actually_compiles
    ds env d a aGood 0 arm armSyntax dSyntax
  obtain ⟨rest,removed,restGood⟩ := subtracting_a_declared_head_from_a_raw_row_remains_public a.row aGood.row d.key
  have both := merging_valid_ground_values_preserves_public_syntax_and_raw_names aGood.printable
    oGood.printable aGood.value oGood.value
  have fresh := a_valid_arm_does_not_mention_the_local_payload_port o oGood 0
  refine ⟨⟨merged a.ty o.ty,joined rest (joined .empty o.row)⟩,?_ ,
    ⟨both.1,both.2,raw_ground_joined restGood (raw_ground_joined (a := .empty) raw_none oGood.row)⟩⟩
  have notMem : (.param (.site 0) : Name (Port n)) ∉ codeSlots o := by simpa using fresh
  simp [notMem,compile,declared,allow,performed,ports,ran,removed,bind,Option.pure_def,Core.PresenceGeneration.CompTerm.pure]

theorem source_scalar_boundary_has_a_real_valid_draft
    (i : Input s) (allowed : scalarPublicScope i = true) :
    ∃ (a : Code n), draft i = some ⟨[],a⟩ ∧ Valid a := by
  obtain ⟨ds,ctx,t⟩ := i
  obtain ⟨gate,external⟩ := Bool.and_eq_true_iff.mp allowed
  cases t <;> try cases gate
  case handler perm op action ret arm =>
    cases ret <;> try cases gate
    case var i =>
      cases i with
      | succ j => cases gate
      | zero =>
        cases listed : ds[op]? with
        | none => simp [scalarScope,listed] at gate
        | some d =>
          simp only [scalarScope,listed,Option.map_some,Option.getD_some,Bool.and_eq_true] at gate
          obtain ⟨⟨⟨_,auth,sign⟩,actionGate⟩,armGate⟩ := gate
          let env := ctx.map (Yulang.I146.C698.Shared.Assembly.Ground.external (n := n))
          have envValid : ∀ x ∈ env, Valid x := by
            intro x mem
            obtain ⟨old,seen,rfl⟩ := List.mem_map.mp mem
            exact authored_public_external_is_valid old ((List.all_eq_true.mp external) old seen)
          have actionGood : scalarAction ds env.length action = true := by simpa [env] using actionGate
          obtain ⟨a,read,valid⟩ := valid_ground_handler_code_is_actually_emitted
            ds env d perm op action arm listed auth envValid actionGood armGate sign
          refine ⟨a,?_ ,valid⟩
          change (do
            let (o,_) ← compile ds env (.handler perm op action (.var 0) arm) 0
            if (codeSlots o).any (fun x => match x with | .param _ => true | _ => false)
              then none else some (⟨[],o⟩ : Draft n)) = some ⟨[],a⟩
          rw [read]
          change (if (codeSlots a).any (fun x => match x with | .param _ => true | _ => false)
              then none else some (⟨[],a⟩ : Draft n)) = some ⟨[],a⟩
          split
          · rename_i forbidden
            obtain ⟨x,mem,yes⟩ := List.any_eq_true.mp forbidden
            cases x <;> try cases yes
            exact False.elim (every_name_in_valid_code_is_raw valid _ mem)
          · rfl

theorem the_scalar_gate_guarantees_a_real_public_checked_choice
    (i : Input s) (inside : scalarPublicScope i = true) :
    (scalarRead (n := n) i).isSome = true := by
  obtain ⟨out,actual,okay⟩ := source_scalar_boundary_has_a_real_valid_draft (n := n) i inside
  obtain ⟨shown,pass⟩ := valid_code_passes_the_same_checker out okay
  unfold scalarRead
  split
  · rename_i no
    rw [no] at actual
    contradiction
  · rename_i d got
    have same : d = (⟨[],out⟩ : Draft n) := Option.some.inj (got.symm.trans actual)
    subst d
    split
    · rename_i fail
      change checked [] out = none at fail
      rw [fail] at pass
      contradiction
    · rfl

end Yulang.I147.C704.ScalarProof
