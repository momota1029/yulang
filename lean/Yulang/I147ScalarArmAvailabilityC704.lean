import Yulang.I147ScalarActionAvailabilityC704

/-! Independent source rules for the two supported handler arms:
literal return and actual application of the local continuation
to its payload. The latter is only selected when its binder ports
have the same written base or the same relay variable. -/
namespace Yulang.I147.C704.ScalarProof

open CommonEffectRequestGeneration (Declaration Declarations)
open Core.PresenceGeneration (TyTerm CompTerm RowTerm)
open Yulang.I141.C675 (Resolved)
open Yulang.I145.C697.Emitter (eqTy eqRow)
open Yulang.I145.C697.Surface (Existing)
open Yulang.I146.C698.Shared (Name)
open Yulang.I146.C698.Shared.Assembly (Port Value)
open Yulang.I146.C698.Shared.Assembly.Ground
open Inference (Base)

def relayVariable (j : Nat) : Value n := .var (.param (.site j))

def continuation (action : Code n) (value : Value n) : Code n :=
  .pure (.arrow value .empty action.ty action.row)

theorem relay_yields_the_same_written_variable_in_both_ports
    (d : Declaration Empty) (a : Code n) (j : Nat) (ok : relay d = true) :
    handlerPorts d a j = some (.pure (relayVariable j), continuation a (relayVariable j)) := by
  have one := relay_local_count_is_one d ok
  have positive : d.locals ≠ 0 := by omega
  simp [handlerPorts,positive,ok,relayVariable,continuation,bind,Option.pure_def]

theorem base_ports_are_formed_from_the_two_written_values
    (d : Declaration Empty) (a : Code n) (j : Nat) (zero : d.locals = 0)
    (b c : Base) (inTy : d.input = .base b) (outTy : d.output = .base c) :
    handlerPorts d a j = some (.pure (.base b), continuation a (.base c)) := by
  have one : liftType (n := n) zero d.input = .base b := by rw [inTy]; rfl
  have two : liftType (n := n) zero d.output = .base c := by rw [outTy]; rfl
  simp [handlerPorts,zero,one,two,continuation,bind,Option.pure_def]

theorem selected_literal_handler_ports_exist
    (d : Declaration Empty) (a : Code n) (j : Nat) (b : Base)
    (ok : handlerDeclaration d (.lit b : Resolved s) = true) :
    ∃ payload resume, handlerPorts d a j = some (payload,resume) := by
  rcases Bool.or_eq_true_iff.mp ok with rec | wide
  · exact ⟨_,_,relay_yields_the_same_written_variable_in_both_ports d a j rec⟩
  · obtain ⟨both,right⟩ := Bool.and_eq_true_iff.mp wide
    obtain ⟨zero,left⟩ := Bool.and_eq_true_iff.mp both
    obtain ⟨x,readX⟩ := Option.isSome_iff_exists.mp left
    obtain ⟨y,readY⟩ := Option.isSome_iff_exists.mp right
    exact ⟨_,_,base_ports_are_formed_from_the_two_written_values d a j (beq_iff_eq.mp zero)
      x y (baseType_some readX) (baseType_some readY)⟩

theorem selected_resume_ports_have_identical_operand_types
    (d : Declaration Empty) (a : Code n) (j : Nat)
    (ok : handlerDeclaration d (.app (.var 1) (.var 0) : Resolved s) = true) :
    ∃ t : Value n, handlerPorts d a j = some (.pure t,continuation a t) ∧ eqTy t t = true := by
  rcases Bool.or_eq_true_iff.mp ok with rec | base
  · exact ⟨relayVariable j,relay_yields_the_same_written_variable_in_both_ports d a j rec,by
      simp [relayVariable,eqTy]⟩
  · obtain ⟨h0,hcase⟩ := Bool.and_eq_true_iff.mp base
    cases x : baseType d.input with
    | none => simp [closedSameBase,x] at base
    | some b =>
      cases y : baseType d.output with
      | none => simp [closedSameBase,y] at base
      | some c =>
        have bc : b = c := by
          rw [x,y] at hcase
          exact beq_iff_eq.mp hcase
        subst c
        exact ⟨.base b,
          base_ports_are_formed_from_the_two_written_values d a j (beq_iff_eq.mp h0)
            b b (baseType_some x) (baseType_some y),by cases b <;> rfl⟩

theorem the_actual_continuation_application_does_not_return_the_payload_slot
    (ds : Declarations Empty) (env : List (Code n)) (action : Code n) (t : Value n)
    (slot : Nat) (fit : eqTy t t = true) :
    compile ds ((.pure t)::continuation action t::env) (.app (.var 1) (.var 0) : Resolved s) slot =
      some (⟨action.ty,joined .empty action.row⟩,slot) := by
  have same : eqRow (.empty : RowTerm (Name (Port n))) .empty = true := rfl
  simp [compile,bind,Option.pure_def,continuation,CompTerm.pure,fit,same]

theorem every_selected_operation_arm_actually_compiles
    (ds : Declarations Empty) (env : List (Code n)) (d : Declaration Empty)
    (a : Code n) (v : Valid a) (j : Nat) (arm : Resolved s)
    (kind : armSource arm = true) (signature : handlerDeclaration d arm = true) :
    ∃ payload resume out : Code n,
      handlerPorts d a j = some (payload,resume) ∧
      compile ds (payload::resume::env) arm (j+1) = some (out,j+1) ∧ Valid out := by
  cases arm <;> try cases kind
  case lit b =>
    obtain ⟨payload,resume,ports⟩ := selected_literal_handler_ports_exist (s := s) d a j b signature
    exact ⟨payload,resume,.pure (.base b),ports,rfl,literal_payload_code_is_valid b⟩
  case app f x =>
    cases f <;> try cases kind
    case var k =>
      cases k with
      | zero => cases kind
      | succ k =>
        cases k with
        | succ k => cases kind
        | zero =>
          cases x <;> try cases kind
          case var k =>
            cases k with
            | succ k => cases kind
            | zero =>
              obtain ⟨t,ports,fit⟩ := selected_resume_ports_have_identical_operand_types (s := s) d a j signature
              exact ⟨.pure t,continuation a t,_,ports,
                the_actual_continuation_application_does_not_return_the_payload_slot ds env a t (j+1) fit,
                ⟨v.printable,v.value,raw_ground_joined (a := .empty) raw_none v.row⟩⟩

end Yulang.I147.C704.ScalarProof
