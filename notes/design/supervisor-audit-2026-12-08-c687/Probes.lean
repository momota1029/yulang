import Yulang.I143VariantDecoder687
import Yulang.I143FixedSend687
import Yulang.I143OneWeakening687
import Yulang.I143ClauseBudget687
import Yulang.I143CapturedReadback687
import Yulang.I143NoRigidRecovery678
import Yulang.I143PackedRowFixture686
import Yulang.I143FreshKeyCopy686
import Yulang.I143OpenMeetBarrier686
import Audit.I143C687VariantPath

/-! Independent differential controls for the frozen C677 and final C687 entries. -/
namespace Yulang.SupervisorAuditC687

open I142.C677
open I141.C675 (Resolved Outcome Alternative)
open I143.C687
open CommonEffectRequestGeneration (Declaration Computation)
open Core.PresenceGeneration (Comp CompTerm)

set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

private def operation (key : Nat) : Declaration Empty :=
  ⟨0, key, [], .base .unit, .base .bool⟩

private def pureGate (tag : Inference.Base) : External :=
  ⟨.arrow (.base tag) .empty (.base tag) .empty, []⟩

private def act : Resolved 1 := .request 0 (.lit .unit)

private def handle (op : Nat) (action arm : Resolved 1) : Resolved 1 :=
  .handler .all op action (.var 0) arm

private def program (body : Resolved 1) (context : List External := []) : Input 1 :=
  ⟨[operation 89, operation 97], context, body⟩

private def gate (body : Resolved 1) : Input 1 := program (.app (.var 0) body) [pureGate .bool]

private def sameKey (i : Input 1) : Input 1 :=
  { i with declarations := [operation 89, operation 89] }

private def allowed := gate (handle 0 act (.lit .bool))
private def wrongKey := gate (handle 1 act (.lit .bool))
private def denied := gate (.handler (.only [97]) 0 act (.var 0) (.lit .bool))

private def external (heads : List Nat) : Input 1 :=
  program (.letE (.var 0) (.lit .unit)) [⟨.base .int, heads⟩]

private def gatedExternal (heads : List Nat) : Input 1 :=
  program (.app (.var 0) (.letE (.var 1) (.lit .unit)))
    [pureGate .unit, ⟨.base .int, heads⟩]

private def lifted : Resolved 1 := .boundary (.protect 0 (.only [97])) act
private def discharged : Resolved 1 := .boundary (.release 0 (.only [97])) lifted
private def wrongRelease : Resolved 1 := .boundary (.release 0 (.only [89])) lifted

private def returned (i : Input s) : Bool := !(infer i).alternatives.isEmpty

private def rejected (i : Input s) : Bool :=
  match infer i with
  | .rejected => true
  | _ => false

private def malformed (i : Input s) : Bool :=
  match infer i with
  | .malformedDeclarations => true
  | _ => false

-- These mutations change the input table, permission, boundary mask or external row.
#guard returned allowed
#guard rejected wrongKey
#guard malformed (sameKey wrongKey) && (sameKey wrongKey).declarations.wellKinded
#guard rejected denied
example : allowed.body.coreView = denied.body.coreView := rfl
#guard rejected (gate (handle 0 lifted (.lit .bool)))
#guard returned (gate (handle 0 discharged (.lit .bool)))
#guard rejected (gate (handle 0 wrongRelease (.lit .bool)))
#guard returned (external [107, 109])
#guard rejected (gatedExternal [107, 109]) && returned (gatedExternal [])
#guard rejected (program (.app (.lit .int) act))

/-- An independently chosen external row yields sound instances of actual alternatives. -/
theorem external_sound (a : Alternative 1) (mem : a ∈ (infer (external [107, 109])).alternatives)
    (r : a.RParameters) (v : a.VParameters) :
    Declarative (external [107, 109]) (a.instantiate r v) :=
  resolved_recursive_core_sound142 1 _ ⟨rfl, by decide⟩ a mem r v

/-- A branch containing two computed projections, with no handler or external bindings. -/
def chooseProjection : Input 1 := ⟨[], [], .branch (.lit .bool)
  (.fst (.pair (.lit .int) (.lit .bool)))
  (.snd (.pair (.lit .unit) (.lit .int)))⟩

/-- The new source control passes the final coverage predicate in the kernel. -/
theorem new_covered : VariantPathResume.covered chooseProjection = true := by
  have direct : DirectReceipt.checked chooseProjection = true := by cbv
  simp only [VariantPathResume.covered, FinalCheckedEntry.checked, CycleEntry.checked,
    CheckedImage.covered, direct, Bool.true_or]

/-- The nonfunction mutation passes coverage because it is certified untypable. -/
theorem negative_covered :
    VariantPathResume.covered EchoApply.missingFunction = true := by
  have h : LiteralCallReject.check EchoApply.missingFunction = true := by cbv
  simp only [VariantPathResume.covered, FinalCheckedEntry.checked, CycleEntry.checked,
    CycleEntry.later, PipelineImage.check, h, Bool.or_true, Bool.true_or]

#guard (VariantPathResume.final EchoApply.missingFunction).alternatives.isEmpty
#guard !(VariantPathResume.final EchoApply.missingFunction).residual.isSome
#guard !(VariantPathResume.final chooseProjection).alternatives.isEmpty

private def probe (name : String) (i : Input s) : String × Bool × Bool × Bool :=
  let final := VariantPathResume.final i
  (name, VariantPathResume.covered i, !final.alternatives.isEmpty, final.residual.isSome)


private def twoUses : Resolved 1 :=
  .pair (.app (.var 1) (.app (.var 0) (.lit .bool)))
    (.app (.var 2) (.app (.var 0) (.lit .int)))

private def polyLet (rhs : Resolved 1) : Input 1 :=
  program (.letE rhs twoUses) [pureGate .bool, pureGate .int]

private def id : Resolved 1 := .lam (.var 0)


/-- The direct certificate for the actual captured-let clauses passes final coverage. -/
theorem both_covered : VariantPathResume.covered CapturedBoth.input = true := by
  simp only [VariantPathResume.covered, FinalCheckedEntry.checked, CycleEntry.checked,
    CheckedImage.covered, CapturedReadbackAudit.check, Bool.true_or]

/-- Every shared captured row in the fixture has readback from the final entry. -/
theorem both_readback (captured : Common.Row) :
    PipelineImage.Image (VariantPathResume.final CapturedBoth.input)
      (CapturedBoth.witnessed captured) :=
  (VariantPathResume.final_exact _ CapturedReadback.admissible both_covered _).mp
    (CapturedBoth.two_uses captured)

/-- The unsupported mixed-variance continuation still has a declarative result. -/
theorem cross_declared :
    Declarative (I143.C683.LayoutAudit.actual VariantAudit.cross) (.top, Common.rowEmpty) :=
  VariantAudit.typed VariantAudit.cross


-- One occurrence already disproves joint union closure.
open I143.C686 in
example : DisjointRows.Disjoint (DisjointRows.left 0) (DisjointRows.right 0) ∧
    DisjointRows.Disjoint (DisjointRows.left 1) (DisjointRows.right 1) ∧
    ¬ DisjointRows.Disjoint
      (Common.rowJoin (DisjointRows.left 0) (DisjointRows.left 1))
      (Common.rowJoin (DisjointRows.right 0) (DisjointRows.right 1)) :=
  ⟨DisjointRows.each_disjoint 0, DisjointRows.each_disjoint 1,
    DisjointRows.cross 0 1 (by decide)⟩

#print axioms I143.C685.HandlerPoleBarrier.no_closed_handler_term
#print axioms I143.C686.PackedRowFixture.no_simultaneous_gate
#print axioms I143.C686.FreshKeyCopy.no_arbitrary_cover
#print axioms I143.C683.ClosedOverlapBarrier.union_no_flat
#print axioms I143.C686.OpenMeetBarrier.tied_impossible
#print axioms external_sound
#print axioms new_covered
#print axioms negative_covered
#print axioms both_covered
#print axioms both_readback
#print axioms cross_declared


/-- Run the named controls, with the slow duplicate-field case selected on request. -/
def coverage (args : List String) : IO Unit := do
  let coverageOnly := args.contains "--covered-only"
  let receipts := args.contains "--receipts"
  let names := args.filter (fun arg => arg != "--covered-only" && arg != "--receipts")
  let printProbe {s : Nat} (name : String) (input : Input s) : IO Unit := do
    if names.isEmpty || names.contains name then
      if receipts then
        IO.println (repr (name, "direct", DirectReceipt.checked input))
        IO.println (repr (name, "deferred", DeferredReceipt.checked input))
        IO.println (repr (name, "literal-call rejection", LiteralCallReject.check input))
        let initial := infer input
        IO.println (repr (name, "C677", !initial.alternatives.isEmpty, initial.residual.isSome))
        let raw := DirectReceipt.initial input
        IO.println (repr (name, "initial clause count", ClauseBudget.count raw))
        let prepared := CommonEffectPreparedGeneration.prepare raw
        IO.println (repr (name, "prepared clause count", ClauseBudget.count prepared))
        let rigid := I143.C679.MultiRigidTrial.prepare prepared
        IO.println (repr (name, "C679 clause count", ClauseBudget.count rigid))
        let showCount := fun pass f => do
          let count := ClauseBudget.count f
          IO.println (repr (name, pass, count))
        let dead := I143.C679.DeadChoices.pass rigid
        showCount "DeadChoices" dead
        let capture := I143.C679.CapturedBounds.pass dead
        showCount "CapturedBounds" capture
        let upper := I143.C679.ComputationUpper.pass capture
        showCount "ComputationUpper" upper
        let axes := I143.C680.AxesUpper.pass upper
        showCount "AxesUpper" axes
        let compare := I143.C680.CompareHeads.pass axes
        showCount "CompareHeads" compare
        let capture2 := I143.C679.CapturedBounds.pass compare
        showCount "second CapturedBounds" capture2
        let upper2 := I143.C679.ComputationUpper.pass capture2
        showCount "second ComputationUpper" upper2
        let compare2 := I143.C680.CompareHeads.pass upper2
        showCount "second CompareHeads" compare2
      else if coverageOnly then
        IO.println (repr (name, VariantPathResume.covered input))
      else
        IO.println (repr (probe name input))
  IO.println (if receipts then "(probe, C687 receipt, checked)"
    else if coverageOnly then "(probe, covered)"
    else "(probe, covered, nonempty alternatives, residual)")
  printProbe "echo" EchoApply.input
  printProbe "echo with literal function" EchoApply.missingFunction
  printProbe "strip" (SharedStrip.plain ⟨.base .unit, [SharedStrip.key, SharedStrip.key+1]⟩)
  printProbe "strip2" (SharedStrip.repeated ⟨.base .unit, [SharedStrip.key, SharedStrip.key+1]⟩)
  printProbe "send[Int]" (FixedSend.input 71 (.base .int))
  printProbe "send[Bool]" (FixedSend.input 81 (.base .bool))
  printProbe "one" OneWeakening.input
  printProbe "cross" (I143.C683.LayoutAudit.actual VariantAudit.cross)
  printProbe "new program" chooseProjection

  -- C676's fixtures with their external contracts translated to C677.
  printProbe "unit" (⟨[], [], .lit .unit⟩ : Input 0)
  printProbe "effectful application" (program (.app id act))
  printProbe "literal application" (program (.app (.lit .int) act))
  printProbe "wrong request argument" (program (.request 0 (.lit .int)))
  printProbe "record field" (gate (.field 7 (.record 7 (.lit .bool) (.record 8 (.lit .int) .emptyRecord))))
  printProbe "variant" (program (.variant 7 (.lit .bool)))
  printProbe "field on variant" (gate (.field 7 (.variant 7 (.lit .bool))))
  printProbe "polymorphic let" (polyLet id)
  printProbe "computed let" (polyLet (.app id id))
  printProbe "effectful let" (program (.letE act (.lit .bool)))
  printProbe "effectful let in pure gate" (gate (.letE act (.lit .bool)))
  printProbe "matching arm" allowed
  printProbe "wrong key" wrongKey
  printProbe "colliding keys" (sameKey wrongKey)
  printProbe "denied arm" denied
  printProbe "re-emitting arm" (gate (handle 0 act act))
  printProbe "resuming arm in pure gate" (gate (handle 0 act (.app (.var 1) (.lit .bool))))
  printProbe "protected action" (gate (handle 0 lifted (.lit .bool)))
  printProbe "released action" (gate (handle 0 discharged (.lit .bool)))
  printProbe "echo with payload arm" (⟨EchoApply.input.declarations, [],
    handle 0 (.request 0 (.lit .bool)) (.var 0)⟩ : Input 1)
  printProbe "C681 former counterexample" (I143.C680.FreeAxisFamily.input 31 0 1)
  if names.contains "first field wins" then
    printProbe "first field wins" (gate (.field 7 (.record 7 (.lit .int) (.record 7 (.lit .bool) .emptyRecord))))

end Yulang.SupervisorAuditC687

/-- Print the requested coverage controls when this file is run with Lean. -/
def main (args : List String) : IO Unit := Yulang.SupervisorAuditC687.coverage args
