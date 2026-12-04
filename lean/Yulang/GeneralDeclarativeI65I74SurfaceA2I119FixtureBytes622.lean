import Yulang.GeneralDeclarativeI65I74SurfaceA2I119Composition622
import Yulang.GeneralDeclarativeI65I74SurfaceA2I119FixtureWire622

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
theorem positive_original_byte_decode : decode positiveBytes = some exFile :=
  positive_assembled_bytes622

theorem original_byte_fixture_accepts :
    checkOriginal positiveBytes 15 exClaim exWire = true :=
  actual_post_release_wire_accepts positive_original_byte_decode

theorem on_original_bytes_forged_completion_rejected :
    checkOriginal positiveBytes 15 exClaim {exWire with complete := false} = false :=
  rejects_forged_completion positive_original_byte_decode

theorem on_original_bytes_other_issuer_rejected :
    checkOriginal positiveBytes 15 exClaim
      {exWire with issuer := ⟨13,11⟩, grant := {exWire.grant with issuer := ⟨13,11⟩}} = false :=
  rejects_other_issuer positive_original_byte_decode

theorem on_original_bytes_stale_grant_rejected :
    checkOriginal positiveBytes 15 exClaim
      {exWire with grant := {exWire.grant with phase := 0}} = false :=
  rejects_stale_grant positive_original_byte_decode

theorem on_original_bytes_replaced_write_address_rejected :
    checkOriginal positiveBytes 15 exClaim
      {exWire with writes := exWire.writes.map fun w =>
         if w.address = exWire.grant.address then {w with address := w.address+1} else w} = false :=
  rejects_replaced_write_address positive_original_byte_decode

theorem on_original_bytes_prewrite_value_rejected :
    checkOriginal positiveBytes 15 exClaim
      {exWire with beforeHead := some 2, afterHead := 0} = false :=
  rejects_prewrite_value positive_original_byte_decode

theorem on_original_bytes_nonedge_return_rejected :
    checkOriginal positiveBytes 15 exClaim
      {exWire with returnPaths := [(SurfaceA1Goal570.receiverType 15,[SurfaceA1Goal570.receiverType 15])]} = false :=
  rejects_nonedge_return positive_original_byte_decode

theorem on_original_bytes_empty_return_rejected :
    checkOriginal positiveBytes 15 exClaim
      {exWire with returnPaths := [(SurfaceA1Goal570.receiverType 15,[])]} = false :=
  rejects_empty_return positive_original_byte_decode

theorem on_original_bytes_one_way_alias_rejected :
    checkOriginal positiveBytes 15 exClaim
      {exWire with bindingEq := {exWire.bindingEq with kind := .lower}} = false ∧
    checkOriginal positiveBytes 15 exClaim
      {exWire with bindingEq := {exWire.bindingEq with kind := .upper}} = false :=
  rejects_one_way_alias positive_original_byte_decode

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
