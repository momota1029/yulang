import Yulang.I146OutwardRelocationPrefixC700

/-! An internal trial only. Closing can replace an outward argument
using the shared clamp, but cannot introduce an owner into its own
input or change any result-site identities. No generic proof of the
whole higher-order trial is claimed. -/
namespace Yulang.I146.C700.Relocation

open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port Draft Call)
open Yulang.I146.C698.Shared.Assembly.Ground (Code)
open Yulang.I145.C696.Readback (codeSlots)
open Yulang.I145.C697.Surface (checkTy)
open Yulang.I146.C699.Local (Demand localKey owned withheld noDemandMentions correlatedArrow)
open Yulang.I146.C699.Local.Higher (State)
open Yulang.I146.C699.Local.Seed.Covariant (draftWith finishLocal)
open Yulang.I146.C700.ProductCapture (closeProduct)
open Yulang.I146.C699.Local.Lexical (normalizeInput)
open Yulang.I144.C690.Fragment (Program)

def admissibleOuter (j : Nat) (q : Call n) : Bool := (q.site != j) && checkTy q.input.ty
def noSelf (name : Name (Port n)) (q : Call n) : Bool := !(codeSlots q.input).contains name

def replaceDemand (j : Nat) (inner : List (Call n)) (x : Demand n) : Demand n :=
  ⟨x.owner,rewire j inner x.call⟩

def rewrittenEnd (state : State n) (j ticket : Nat) (outerStack : List Nat) (here : List (Call n)) : State n :=
  {finishLocal state j ticket outerStack with
   internal := {state.internal with calls := state.internal.calls.map (rewire j here)}
   localDemands := (withheld j state.localDemands).map (replaceDemand j here)}

def closingTrial (slot ticket : Nat) (body : Code n) (state : State n) : Option (Code n × State n) :=
  (closeProduct slot ticket body state).orElse (fun _ => do
    let a :: rest := state.active | none
    if a != slot then none else
      let here := owned slot state.localDemands
      let outward := state.internal.calls ++ (withheld slot state.localDemands).map Demand.call
      if outward.all (admissibleOuter slot) && noDemandMentions slot here && checkTy body.ty then
        let done := rewrittenEnd state slot ticket rest here
        if done.internal.calls.all (noSelf (.param .argument)) &&
            done.localDemands.all (fun q => noSelf q.owner.name q.call) then
          return (correlatedArrow slot here body,done)
        else none
      else none)

theorem snapshot_keeps_previous_ledger (state : State n) (slot ticket : Nat) (stack : List Nat)
    (here before after : List (Call n)) (starts : state.internal.calls = before ++ after)
    (fresh : ∀ q ∈ before, localKey slot ∉ codeSlots q.input) :
    (rewrittenEnd state slot ticket stack here).internal.calls = before ++ after.map (rewire slot here) := by
  change state.internal.calls.map (rewire slot here) = _
  rw [starts,older_calls_unchanged _ _ _ _ fresh]

theorem snapshot_keeps_result_sites (state : State n) (slot ticket : Nat) (stack : List Nat)
    (here : List (Call n)) :
    (rewrittenEnd state slot ticket stack here).internal.calls.map Call.site =
      state.internal.calls.map Call.site :=
  identities_unchanged _ _ _

def trialDraft : Program s n → Option (Draft n)
  | .ground x => draftWith closingTrial (normalizeInput x)
  | .family _ => none

def trialDisplay (i : Program s n) : Option (Readback (Port n)) := do
  let d ← trialDraft i
  checked d.allowed d.code

theorem trial_actually_reaches_nested_capture :
    (trialDisplay (Program.ground (n := 1) Yulang.I146.C700.ProductCapture.nestedNegative)).isSome = true := rfl

theorem trial_keeps_guarded_monomorphism :
    trialDisplay (Program.ground (n := 1) Yulang.I146.C699.Local.Monomorphic.bad) = none := rfl

end Yulang.I146.C700.Relocation
