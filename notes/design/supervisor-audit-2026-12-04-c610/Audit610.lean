import Yulang.GeneralDeclarativeI65I74SurfaceA2S5LegacyExamples610
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5CanonicalByteReplay610
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5Actual603

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Canonical610
open Actual S1 S1.File596 S5 S5.Inspect.Packet609
open S5.Inspect.Childless.Examples
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Examples (sameRole)
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I116.Examples
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Canonical610.Examples (referenceClaim)

set_option maxRecDepth 26000
set_option maxHeartbeats 30000000

-- Use the original public proposition directly, without assuming a runner.
theorem frozen_applies_to_spare :
    ∃ k p r w, k.lower noImpl 12 = some p ∧
      I116.ExactFileEvidence noImpl 12 seedCall p r w ∧
      I116.checkOriginalFile k noImpl 12 r w = true := by
  obtain ⟨k, _, complete⟩ := Legacy.unchanged_surface_no_false_rejection_A594I116_holds
  have sc : SyntaxScope noImpl := by decide
  have call : CallAt noImpl 12 seedCall := rfl
  have pos : I116.SourceAccepts noImpl seedCall (actualPick positive seedCall)
      (actualAfter positive seedCall) := by decide
  obtain ⟨p,r,w,lower,ev,_,_,_,ok⟩ := complete noImpl 12 seedCall _ _ sc call pos
  exact ⟨k,p,r,w,lower,ev,ok⟩

theorem physical_applies_to_spare :
    ∃ p r w, runner.lower noImpl 12 = some p ∧
      ExactPhysicalFileEvidence noImpl.text.toByteArray noImpl 12 seedCall p r w ∧
      I116.checkOriginalFile runner noImpl 12 r w = true := by
  have sc : SyntaxScope noImpl := by decide
  have call : CallAt noImpl 12 seedCall := rfl
  have pos : I116.SourceAccepts noImpl seedCall (actualPick positive seedCall)
      (actualAfter positive seedCall) := by decide
  obtain ⟨p,r,w,lower,ev,_,_,_,ok⟩ :=
    scoped_canonical_original_file_checker_holds.2 noImpl 12 seedCall _ _ sc call pos
  exact ⟨p,r,w,lower,ev,ok⟩

private theorem rejectBoth {f : File} {q : Nat} {c : Call}
    (sc : SyntaxScope f) (call : CallAt f q c)
    (noPositive : ∀ s a, ¬ I116.SourceAccepts f c s a) (r : Report) (w : I116.FileWire) :
    I116.checkOriginalFile runner f q r w = false ∧
    I116.checkOriginalFile Legacy.frozenWitnessRunner f q r w = false := by
  constructor
  · cases run : I116.checkOriginalFile runner f q r w with
    | false => rfl
    | true =>
      obtain ⟨_,_,⟨_,s,a,accepts,_,_,_⟩,_⟩ :=
        (scoped_canonical_original_file_checker_holds.1 f q c r w sc call).mp run
      exact False.elim (noPositive s a accepts)
  · cases run : I116.checkOriginalFile Legacy.frozenWitnessRunner f q r w with
    | false => rfl
    | true =>
      obtain ⟨_,_,_,s,a,accepts,_,_,_⟩ :=
        (Legacy.frozen_witness_file_entry_recomputes_the_actual_prepared_original sc call).mp run
      exact False.elim (noPositive s a accepts)

private theorem noAcceptedOutcome {f : File} {c : Call}
    (h : I116.sourceOutcome f c = .noPositiveTrace) :
    ∀ s a, ¬ I116.SourceAccepts f c s a := by
  intro s a accepts
  unfold I116.SourceAccepts at accepts
  rw [h] at accepts
  contradiction

theorem competing_roles_refuse_every_claim (r : Report) (w : I116.FileWire) :
    I116.checkOriginalFile runner rightHead 13 r w = false ∧
    I116.checkOriginalFile Legacy.frozenWitnessRunner rightHead 13 r w = false :=
  rejectBoth (by decide) (show CallAt rightHead 13 seedCall from rfl)
    (noAcceptedOutcome (by decide)) r w

theorem competing_root_impls_refuse_every_claim (r : Report) (w : I116.FileWire) :
    I116.checkOriginalFile runner sameRole 12 r w = false ∧
    I116.checkOriginalFile Legacy.frozenWitnessRunner sameRole 12 r w = false :=
  rejectBoth (by decide) (show CallAt sameRole 12 seedCall from rfl)
    (noAcceptedOutcome (by decide)) r w

theorem competing_child_impls_refuse_every_claim (r : Report) (w : I116.FileWire) :
    I116.checkOriginalFile runner ambiguous 12 r w = false ∧
    I116.checkOriginalFile Legacy.frozenWitnessRunner ambiguous 12 r w = false :=
  rejectBoth (by decide) (show CallAt ambiguous 12 seedCall from rfl)
    (noAcceptedOutcome (by decide)) r w

-- The reservation list is an independently read authored S2 table.
theorem direct_has_reservation_24_and_no_reservation_30 :
    (S2.sourceReservations actualDirect609).map S2.Reservation.id = [24] := by decide

example : I116.SurfaceNoFalseRejectionA594I116 :=
  Legacy.unchanged_surface_no_false_rejection_A594I116_holds

example : ScopedCanonicalOriginalFile610 :=
  scoped_canonical_original_file_checker_holds

#print axioms Legacy.unchanged_surface_no_false_rejection_A594I116_holds
#print axioms scoped_canonical_original_file_checker_holds
#print axioms untrusted_original_bytes_iff_recovered_authored_call_and_exact_physical_evidence
#print axioms competing_roles_refuse_every_claim
#print axioms competing_root_impls_refuse_every_claim
#print axioms Legacy.Examples.fixed_legacy_and_physical_file_entries_differ_at_a_real_written_literal
#print axioms competing_child_impls_refuse_every_claim
#print axioms direct_has_reservation_24_and_no_reservation_30
#print axioms frozen_applies_to_spare
#print axioms physical_applies_to_spare

def archivePrefix := "snapshot/notes/handoff/verification/c594/"

def require (test : Bool) (message : String) : IO Unit :=
  unless test do throw (IO.userError message)

def loadFixture (path : String) (expected : File) : IO (ByteArray × File) := do
  let bytes ← IO.FS.readBinFile path
  require (bytes == expected.text.toByteArray) s!"{path}: bytes differ from theorem fixture"
  let some decoded := decodeOriginalAssociatedFile bytes
    | throw (IO.userError s!"{path}: Lean decoder refused the original bytes")
  require (decoded.text == expected.text && decoded.rows == expected.rows)
    s!"{path}: decoded rows or physical positions differ"
  return (bytes, decoded)

def auditPositive (path : String) (f : File) (q : Nat) (c : Call) (slots : List Nat) :
    IO (Report × I116.FileWire) := do
  let (bytes, decoded) ← loadFixture path f
  let some (report, wire) := referenceClaim decoded q c slots
    | throw (IO.userError s!"{path}: no source report")
  require (wire.core.writePlaces.map Prod.fst == slots) s!"{path}: unexpected reference slots"
  let physical := checkOriginalBytes bytes q report wire
  let filePhysical := I116.checkOriginalFile runner decoded q report wire
  let legacy := I116.checkOriginalFile Legacy.frozenWitnessRunner decoded q report wire
  IO.println s!"{path} @{q} slots={slots}: bytes={physical} file={filePhysical} frozen={legacy}"
  require (physical && filePhysical && legacy) s!"{path}: original rejected"
  return (report, wire)

def auditNegative (path : String) (f : File) (q : Nat) (r : Report) (w : I116.FileWire)
    (expectsPacket : Bool) : IO Unit := do
  let (bytes, decoded) ← loadFixture path f
  let packet := (lowerOriginalPacket bytes q).isSome
  let pair := (pairFromTickets bytes decoded q).isSome
  let physical := checkOriginalBytes bytes q r w
  let legacy := I116.checkOriginalFile Legacy.frozenWitnessRunner decoded q r w
  IO.println s!"{path} @{q}: packet={packet} pair={pair} bytes={physical} frozen={legacy}"
  require (packet == expectsPacket && !pair && !physical && !legacy) s!"{path}: unexpected control result"

def audit : IO Unit := do
  let (report, wire) ← auditPositive (archivePrefix ++ "i116/fixtures/spare-no-impl.yu")
    noImpl 12 seedCall [62,66]
  let _ ← auditPositive (archivePrefix ++ "i116/fixtures/spare-wrong-head.yu")
    wrongHead 13 seedCall [66,70]
  let _ ← auditPositive (archivePrefix ++ "fixtures/stone-release.yu")
    releaseStone 11 stoneCall [60,62]
  let _ ← auditPositive (archivePrefix ++ "fixtures/keep-rec.yu") keepsRec 11 keepCall []
  auditNegative (archivePrefix ++ "i116/fixtures/spare-right-head.yu") rightHead 13 report wire false
  auditNegative "same-role-overlap.yu" sameRole 12 report wire false
  auditNegative (archivePrefix ++ "fixtures/ambiguous-output.yu") ambiguous 12 report wire true
  auditNegative (archivePrefix ++ "fixtures/same-head-mismatch.yu") wrongAzure 11 report wire true
  let (directReport, original) ← auditPositive "direct-azure.yu" actualDirect609 4 recLabelCall [24]
  let (bytes, decoded) ← loadFixture "direct-azure.yu" actualDirect609
  let some [(24, output)] := some original.core.writePlaces
    | throw (IO.userError "expected precisely one write to 24")
  let slots := (S2.sourceReservations decoded).map S2.Reservation.id
  require (slots == [24]) "expected 24 to be the only original reservation"
  let mutant := { original with core := { original.core with writePlaces := [(30,output)] } }
  let physical := checkOriginalBytes bytes 4 directReport mutant
  let filePhysical := I116.checkOriginalFile runner decoded 4 directReport mutant
  let legacy := I116.checkOriginalFile Legacy.frozenWitnessRunner decoded 4 directReport mutant
  IO.println s!"direct slot mutation 24 -> 30, reservations={slots}: bytes={physical} file={filePhysical} frozen={legacy}"
  require (!physical && !filePhysical && legacy) "fresh-slot mutation was not distinguished"
  let (spareBytes, spareDecoded) ← loadFixture (archivePrefix ++ "i116/fixtures/spare-no-impl.yu") noImpl
  let rawOrderMutant := { wire with rawAddresses := wire.rawAddresses.reverse }
  let rawStepMutant := { wire with rawSteps := [.selected 7 2] }
  for (label, altered) in [("raw order reversed", rawOrderMutant), ("preloaded raw step", rawStepMutant)] do
    let physical := checkOriginalBytes spareBytes 12 report altered
    let legacy := I116.checkOriginalFile Legacy.frozenWitnessRunner spareDecoded 12 report altered
    IO.println s!"{label}: physical={physical} frozen={legacy}"
    require (!physical && !legacy) s!"{label} was accepted"
  IO.println "PASS"

#eval audit
