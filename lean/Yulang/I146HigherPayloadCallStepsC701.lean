import Yulang.I146HigherPayloadTraversalC701

namespace Yulang.I146.C701.Signed.Higher

open Core.PresenceGeneration (CompTerm TyTerm RowTerm)
open Yulang.I141.C675 (Resolved)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port Build Call base)
open Yulang.I146.C698.Shared.Assembly.Ground (Code joined)
open Yulang.I146.C699.Local (localArrow noDemandMentions noDemandMentions_iff localKey)
open Yulang.I146.C699.Local.Higher (State Val addCall closeFormal)
open Yulang.I146.C699.Local.ScalarLambda (binder)
open Yulang.I146.C700.SelfDemand (sealedRoot)
open Yulang.I146.C701.Walk (scan materialize walk)
open Yulang.I146.C701.TreeModel (site callCode)
open Yulang.I146.C701.Covariant.Data (Shape argument_depth_positive)
open Yulang.I145.C696.Readback (codeSlots)
open Yulang.I146.C701.Signed (permittedValue)

def openedState : State n := ⟨⟨1,[],[]⟩,1,[0],[0],[]⟩
def recording (a : Shape) : State n :=
  ⟨⟨2,[],[]⟩,1,[0],[0],[⟨.formal 0,⟨a.code,1⟩⟩]⟩
def afterClosure : State n := ⟨⟨2,[],[]⟩,1,[],[],[]⟩
def previewStart : State n := ⟨base,0,[],[],[]⟩

def openedResult : Code n := ⟨(site 1).ty,joined (site 0).row (site 1).row⟩

def emittedInner (a : Shape) : Code n :=
  let j := localKey (n := n) 0
  let ret := localKey (n := n) 1
  let demand := TyTerm.arrow a.code.ty a.code.row (.var ret) (.var ret)
  .pure (.arrow (.inter demand .top) (.var j) (.var ret) (.join (.var j) (.var ret)))

theorem earlier_payload_does_not_contain_formal_zero (a : Shape) :
    localKey (n := n) 0 ∉ codeSlots a.code := by
  intro h
  have impossible := code_payload_only_names_root a _ h
  cases impossible

theorem actual_local_call_records_payload (a : Shape) :
    signedCall (site 0) a.code openedState = some (openedResult (n := n),recording a) := by
  have clear := earlier_payload_does_not_contain_formal_zero (n := n) a
  change (Name.param (.site 0) : Name (Port n)) ∉ codeSlots a.code at clear
  change addCall (site 0) a.code openedState = _
  simp [addCall,site,openedState,clear,recording,openedResult,CompTerm.var,
    Yulang.I146.C699.Local.Higher.allocate,Yulang.I146.C698.Shared.Assembly.Higher.reserve]

theorem actual_local_close_of_payload (a : Shape) :
    closeFormal localArrow 0 0 (openedResult (n := n)) (recording a) =
      some (emittedInner a,afterClosure) := by
  have no : noDemandMentions 0 ([⟨a.code,1⟩] : List (Call n)) = true := by
    apply (noDemandMentions_iff _ _).mpr
    intro c mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨earlier_payload_does_not_contain_formal_zero (n := n) a,Nat.succ_ne_zero _⟩
  change (localArrow 0 [⟨a.code,1⟩] (openedResult (n := n))).bind
    (fun q => some (q,afterClosure)) = _
  simp [localArrow,no,openedResult,site,emittedInner,Yulang.I146.C699.Local.finMeet,
    Yulang.I146.C699.Local.absentFromValue,Yulang.I146.C698.Shared.Assembly.Higher.demand,
    localKey,CompTerm.var,joined,Yulang.I145.C697.Emitter.eqRow]

def environment (s : Nat) : List (Val n s) := [.code (site 0),.code (.var binder)]

theorem actual_inner_call_step (a : Shape) (fuel : Nat) (room : a.depth ≤ fuel) :
    scan [] (localArrow (n := n)) signedCall (fuel+1) (environment s)
      (.app (.var 0) (payloadAt 1 a)) openedState =
      some (.code openedResult,recording a) := by
  have positive := argument_depth_positive a
  obtain ⟨k,rfl⟩ : ∃ k, fuel = k+1 := ⟨fuel-1,by omega⟩
  rw [scan]
  rw [show scan [] (localArrow (n := n)) signedCall (k+1) (environment s) (.var 0) openedState =
    some (.code (site 0),openedState) from rfl]
  have argument := evaluated_payload_has_no_generated_calls [] (localArrow (n := n)) signedCall a
    (environment s) (j := 1) rfl (openedState (n := n)) (k+1) room
  simp only [bind,Option.bind_some,argument,reify_code_succeeds_immediately,
    actual_local_call_records_payload,Option.pure_def]

def waiting : State n := ⟨base,1,[0],[],[]⟩

def saved (a : Shape) : Val n s :=
  .closure 0 (.app (.var 0) (payloadAt 1 a)) [.code (.var binder)]

theorem actual_saved_payload_reifies (a : Shape) (fuel : Nat) (room : a.depth ≤ fuel) :
    materialize [] (localArrow (n := n)) signedCall (fuel+2) (saved (s := s) a) waiting =
      some (emittedInner a,afterClosure) := by
  have running := actual_inner_call_step (s := s) (n := n) a fuel room
  change (do
    let (v,st) ← scan [] localArrow signedCall (fuel+1) (environment (n := n) s)
      (.app (.var 0) (payloadAt 1 a)) openedState
    let (c,done) ← materialize [] localArrow signedCall (fuel+1) v st
    closeFormal localArrow 0 0 c done) = _
  rw [running]
  simp only [bind,Option.bind_some,reify_code_succeeds_immediately,actual_local_close_of_payload]

theorem signed_supports_emitted_inner (a : Shape) :
    permittedValue true (emittedInner (n := n) a).ty = true := by
  simp [emittedInner,CompTerm.pure,permittedValue,permittedRow,localKey,binder,
    Yulang.I146.C701.Covariant.fixedNames,Yulang.I145.C696.Readback.rowSlots,payload_code_positive]

def completed (a : Shape) : State n :=
  ⟨⟨3,[⟨emittedInner a,2⟩],[]⟩,1,[],[],[]⟩

theorem actual_outer_call_records_reified_code (a : Shape) :
    signedCall (.var binder) (emittedInner a) afterClosure =
      some (callCode 2,completed (n := n) a) := by
  change (if permittedValue true (emittedInner (n := n) a).ty then some (callCode 2,completed a) else none) = _
  rw [signed_supports_emitted_inner]
  rfl

def payloadBody (a : Shape) : Resolved s :=
  .app (.var 0) (.lam (.app (.var 0) (payloadAt 1 a)))

theorem actual_outer_walk (a : Shape) (fuel : Nat) (room : a.depth ≤ fuel) :
    scan [] (localArrow (n := n)) signedCall (fuel+3) [.code (.var binder)] (payloadBody (s := s) a) previewStart =
      some (.code (callCode 2),completed a) := by
  rw [payloadBody,scan]
  rw [show scan [] (localArrow (n := n)) signedCall (fuel+2) [.code (.var binder)] (.var 0) previewStart =
    some (.code (.var binder),previewStart) from rfl]
  have captured : scan [] (localArrow (n := n)) signedCall (fuel+2) [.code (.var binder)]
      (.lam (.app (.var 0) (payloadAt (s := s) 1 a))) previewStart = some (saved a,waiting) := rfl
  simp only [bind,Option.bind_some,captured,actual_saved_payload_reifies a fuel room,
    actual_outer_call_records_reified_code,Option.pure_def]

end Yulang.I146.C701.Signed.Higher
