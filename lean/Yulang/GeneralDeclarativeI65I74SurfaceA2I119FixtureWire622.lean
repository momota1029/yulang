import Yulang.GeneralDeclarativeI65I74SurfaceA2I119FixtureData622

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
theorem literal_realize_exact : realize exFile 15 = some (exClaim,exWire) := by rfl

private theorem normalized_check622 {bytes : ByteArray} (decoded : decode bytes = some exFile) (w : Wire) :
    checkOriginal bytes 15 exClaim w = decide (exWire = w) := by
  simp only [checkOriginal,decoded,Option.bind_eq_bind,Option.bind_some,
    literal_realize_exact,Option.some.injEq,Prod.mk.injEq,true_and]

theorem actual_post_release_wire_accepts {bytes : ByteArray} (decoded : decode bytes = some exFile) :
    checkOriginal bytes 15 exClaim exWire = true := by
  rw [normalized_check622 decoded]
  exact decide_eq_true rfl

private theorem rejects_different_wire622 {bytes : ByteArray} (decoded : decode bytes = some exFile) {w : Wire} (h : w ≠ exWire) :
    checkOriginal bytes 15 exClaim w = false := by
  rw [normalized_check622 decoded]
  exact decide_eq_false (fun eq => h eq.symm)

theorem rejects_forged_completion {bytes : ByteArray} (decoded : decode bytes = some exFile) :
    checkOriginal bytes 15 exClaim {exWire with complete := false} = false := by
  apply rejects_different_wire622 decoded
  intro eq
  have h := congrArg Wire.complete eq
  change false = true at h
  cases h

theorem rejects_other_issuer {bytes : ByteArray} (decoded : decode bytes = some exFile) :
    checkOriginal bytes 15 exClaim
      {exWire with issuer := ⟨13,11⟩, grant := {exWire.grant with issuer := ⟨13,11⟩}} = false := by
  apply rejects_different_wire622 decoded
  intro eq
  have h := congrArg (fun w : Wire => w.issuer) eq
  change (⟨13,11⟩ : Issuer) = ⟨14,11⟩ at h
  cases h

theorem rejects_stale_grant {bytes : ByteArray} (decoded : decode bytes = some exFile) :
    checkOriginal bytes 15 exClaim
      {exWire with grant := {exWire.grant with phase := 0}} = false := by
  apply rejects_different_wire622 decoded
  intro eq
  have h := congrArg (fun w : Wire => w.grant.phase) eq
  change (0 : Nat) = 1 at h
  cases h

theorem rejects_replaced_write_address {bytes : ByteArray} (decoded : decode bytes = some exFile) :
    checkOriginal bytes 15 exClaim
      {exWire with writes := exWire.writes.map fun w =>
         if w.address = exWire.grant.address then {w with address := w.address+1} else w} = false := by
  apply rejects_different_wire622 decoded
  intro eq
  have h := congrArg (fun w : Wire => w.writes.map fun row => row.address) eq
  change ([87,107,87] : List Nat) = [87,107,86] at h
  cases h

theorem rejects_prewrite_value {bytes : ByteArray} (decoded : decode bytes = some exFile) :
    checkOriginal bytes 15 exClaim
      {exWire with beforeHead := some 2, afterHead := 0} = false := by
  apply rejects_different_wire622 decoded
  intro eq
  have h := congrArg Wire.beforeHead eq
  change (some 2 : Option Nat) = none at h
  cases h

theorem rejects_nonedge_return {bytes : ByteArray} (decoded : decode bytes = some exFile) :
    checkOriginal bytes 15 exClaim
      {exWire with returnPaths := [(SurfaceA1Goal570.receiverType 15,[SurfaceA1Goal570.receiverType 15])]} = false := by
  apply rejects_different_wire622 decoded
  intro eq
  have h := congrArg Wire.returnPaths eq
  change [(62,[62])] = ([] : List (Nat × List Nat)) at h
  cases h

theorem rejects_empty_return {bytes : ByteArray} (decoded : decode bytes = some exFile) :
    checkOriginal bytes 15 exClaim
      {exWire with returnPaths := [(SurfaceA1Goal570.receiverType 15,[])]} = false := by
  apply rejects_different_wire622 decoded
  intro eq
  have h := congrArg Wire.returnPaths eq
  change [(62,[])] = ([] : List (Nat × List Nat)) at h
  cases h

theorem rejects_one_way_alias {bytes : ByteArray} (decoded : decode bytes = some exFile) :
    checkOriginal bytes 15 exClaim
      {exWire with bindingEq := {exWire.bindingEq with kind := .lower}} = false ∧
    checkOriginal bytes 15 exClaim
      {exWire with bindingEq := {exWire.bindingEq with kind := .upper}} = false := by
  constructor
  · apply rejects_different_wire622 decoded
    intro eq
    have h := congrArg (fun w : Wire => w.bindingEq.kind) eq
    cases h
  · apply rejects_different_wire622 decoded
    intro eq
    have h := congrArg (fun w : Wire => w.bindingEq.kind) eq
    cases h

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
