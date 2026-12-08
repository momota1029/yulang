import Yulang.I146BatchOneUseC700
open Yulang.I141.C675 (Resolved)

/-! Unbounded finite streaming of authored capture uses through the
actual guarded walk. Each use obtains one isolated value/row slot
pair; older requests do not mention the newly opened owner. -/
namespace Yulang.I146.C700.Batch

open Core.PresenceGeneration (CompTerm)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port Call)
open Yulang.I146.C698.Shared.Assembly.Ground (Code joined data)
open Yulang.I146.C699.Local (closeWithValue noDemandMentions noDemandMentions_iff localKey)
open Yulang.I146.C699.Local.Higher (State Val)
set_option maxHeartbeats 600000
open Yulang.I146.C699.Local.Monomorphic.Run (evaluate reify)
open Yulang.I143.C687.CapturedBoth (runAST)
open Yulang.I143.C689.CapturedBatch (tuple)

def Earlier (slot : Nat) (past : List (Call 1)) : Prop :=
  ∀ c ∈ past, c.input = unitCode ∧ c.site < slot

theorem append_call_earlier (slot : Nat) (past : List (Call 1)) (H : Earlier slot past) :
    Earlier (slot+2) (past ++ [callAt slot]) := by
  intro c held
  rcases List.mem_append.mp held with old|new
  · have q := H c old
    exact ⟨q.1,by omega⟩
  · obtain rfl := List.mem_singleton.mp new
    exact ⟨rfl,by simp [callAt]⟩

theorem no_previous_call_mentions_new_local (slot : Nat) (past : List (Call 1)) (H : Earlier slot past) :
    noDemandMentions slot (past ++ [callAt slot]) = true := by
  apply (noDemandMentions_iff _ _).mpr
  intro c held
  have codeUnit : c.input = unitCode := (append_call_earlier _ _ H c held).1
  refine ⟨?_,?_⟩
  · rw [codeUnit]
    intro bad
    change Name.param (Port.site slot) ∈ ([] : List (Name (Port 1))) at bad
    cases bad
  rcases List.mem_append.mp held with old|new
  · have h := (H c old).2
    omega
  · obtain rfl := List.mem_singleton.mp new
    simp [callAt]

def tupleCode : List Bool → Nat → Code 1
  | [],_ => unitCode
  | b::bs,s => .pure (.pair (useCode b s).ty (tupleCode bs (s+2)).ty)

@[simp] theorem tuple_code_pure (bs : List Bool) (s : Nat) :
    (tupleCode bs s).row = .empty := by cases bs <;> rfl

def callStream : List Bool → Nat → List (Call 1)
  | [],_ => []
  | _::bs,s => callAt s :: callStream bs (s+2)

def endState : List Bool → Nat → Nat → List (Call 1) → Bool → State 1
  | [],slot,serial,past,needs => before slot serial past needs
  | _::bs,slot,serial,past,_ =>
    endState bs (slot+2) (serial+2) (past ++ [callAt slot]) false

theorem end_state_formula (uses : List Bool) (slot serial : Nat) (past : List (Call 1)) (needs : Bool) :
    endState uses slot serial past needs =
      before (slot+2*uses.length) (serial+2*uses.length) (past ++ callStream uses slot)
        (uses.isEmpty && needs) := by
  induction uses generalizing slot serial past needs with
  | nil => simp [endState,callStream]
  | cons b tail ih =>
    have q₁ : slot + 2 + 2 * tail.length = slot + 2 * (b :: tail).length := by simp; omega
    have q₂ : serial + 2 + 2 * tail.length = serial + 2 * (b :: tail).length := by simp; omega
    simp [endState,ih,callStream,q₁,q₂,List.append_assoc]

def evaluatedCode (fuel : Nat) (term : Resolved 1) (st : State 1) : Option (Code 1 × State 1) := do
  let (v,k) ← evaluate signatures closeWithValue fuel captured term st
  reify signatures closeWithValue fuel v k

theorem evaluate_pair_step (fuel : Nat) (a b : Resolved 1) (st : State 1) :
    evaluate signatures closeWithValue (fuel+1) captured (.pair a b) st =
      (do
        let (v,i) ← evaluatedCode fuel a st
        let (w,j) ← evaluatedCode fuel b i
        return (Val.code (data .pair v w),j)) := by
  simp only [evaluatedCode,bind_assoc]
  rfl

theorem evaluate_tuple_stream (uses : List Bool) (extra slot serial : Nat)
    (past : List (Call 1)) (needs : Bool) (history : Earlier slot past) :
    evaluate signatures closeWithValue (extra + uses.length + 14) captured (tuple uses) (before slot serial past needs) =
      some (.code (tupleCode uses slot),endState uses slot serial past needs) := by
  induction uses generalizing slot serial past needs with
  | nil => rfl
  | cons b bs ih =>
    have count : extra + (b::bs).length + 14 = (extra + bs.length + 14) + 1 := by simp; omega
    have usesFuel : extra + bs.length + 14 = (extra + bs.length + 2) + 12 := by omega
    let rest := extra + bs.length + 14
    let st := before slot serial past needs
    let after := before (slot+2) (serial+2) (past ++ [callAt slot]) false
    have ranHead : oneUse rest b st = some (useCode b slot,after) := by
      change oneUse (extra + bs.length + 14) b st = _
      rw [usesFuel]
      exact guarded_use_updates_once _ _ _ _ _ _ (no_previous_call_mentions_new_local _ _ history)
    have ranTail := ih (slot+2) (serial+2) (past ++ [callAt slot]) false
      (append_call_earlier _ _ history)
    rw [count]
    simp only [tuple]
    rw [evaluate_pair_step]
    have headCode : evaluatedCode rest (Yulang.I143.C687.CapturedBoth.useAST
        (Yulang.I143.C689.CapturedBatch.index b)) st = some (useCode b slot,after) := ranHead
    rw [headCode]
    simp only [bind,Option.bind_some]
    have reified : reify (s := 1) signatures closeWithValue rest (.code (tupleCode bs (slot+2)))
        (endState bs (slot+2) (serial+2) (past ++ [callAt slot]) false) =
      some (tupleCode bs (slot+2),endState bs (slot+2) (serial+2) (past ++ [callAt slot]) false) := rfl
    have evalTail : evaluatedCode rest (tuple bs) after =
        some (tupleCode bs (slot+2),endState bs (slot+2) (serial+2) (past ++ [callAt slot]) false) := by
      unfold evaluatedCode
      change (evaluate signatures closeWithValue (extra+bs.length+14) captured (tuple bs) after).bind _ = _
      rw [ranTail]
      exact reified
    rw [evalTail]
    have pureCode : data .pair (useCode b slot) (tupleCode bs (slot+2)) = tupleCode (b::bs) slot := by
      unfold data
      rw [show (useCode b slot).row = .empty from rfl,tuple_code_pure]
      rfl
    simp only [Option.bind_some,Option.pure_def,pureCode,endState]


end Yulang.I146.C700.Batch
