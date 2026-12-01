import Yulang.GeneralDeclarativeI65I74G07TreeCodec509

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508

def packNamedMode509 (s : NamedModeReceipt508) : List Nat :=
  let (tagA,slotA,ownerA) := physicalCode508 s.splitRow
  let (tagB,slotB,ownerB) := physicalCode508 s.childRow
  tagA::slotA::ownerA::tagB::slotB::ownerB::encodePath508 s.observed

def parseNamedMode509 : List Nat → Option NamedModeReceipt508
  | tagA::slotA::ownerA::tagB::slotB::ownerB::rest => do
    let a ← readPhysical508 tagA slotA ownerA
    let b ← readPhysical508 tagB slotB ownerB
    let obs ← decodePath508 rest
    pure ⟨obs,a,b⟩
  | _ => none

theorem encoded_named_slot_preserves_its_exact_physical_owner509 (s : NamedModeReceipt508) :
    parseNamedMode509 (packNamedMode509 s) = some s := by
  rcases s with ⟨path,a,b⟩
  cases a <;> cases b <;> simp [packNamedMode509,parseNamedMode509,physicalCode508,readPhysical508,
    replay_roundtrips_every_actual_endpoint_path508]

def packNamedModes509 (s : NamedPaths508) : List Nat :=
  let low := packNamedMode509 s.lower
  let act := packNamedMode509 s.actual
  low.length :: act.length :: (low ++ act ++ packNamedMode509 s.upper)

def parseNamedModes509 : List Nat → Option NamedPaths508
  | nl::na::bits => do
    let l ← parseNamedMode509 (bits.take nl)
    let tail := bits.drop nl
    let a ← parseNamedMode509 (tail.take na)
    let h ← parseNamedMode509 (tail.drop na)
    pure ⟨l,a,h⟩
  | _ => none

theorem encoded_named_modes_roundtrip_in_the_same_order509 (s : NamedPaths508) :
    parseNamedModes509 (packNamedModes509 s) = some s := by
  cases s
  simp [packNamedModes509,parseNamedModes509,List.append_assoc,
    encoded_named_slot_preserves_its_exact_physical_owner509]

def valueProjectionOfKey509 (k : G07Key508) : G07ValueKey508 :=
  ⟨k.parent,k.index,k.authoredOrdinal,k.argument,k.original,k.binder,k.removed⟩

def encodeSelectedPackets509 (k : G07Key508) (w : CataloguedSelectedWire509) : G07Wire508 :=
  let a := encodeValuePaths508 (valueProjectionOfKey509 k) w.sources.endpoints
  let visits := packVisitTree509 w.visits
  ⟨a.locators,a.sourceRows,visits.length :: (visits ++ packNamedModes509 w.sources.named)⟩

def decodeSelectedPackets509 (k : G07Key508) (w : G07Wire508) : Option CataloguedSelectedWire509 := do
  let value ← decodeValuePaths508 (valueProjectionOfKey509 k) {w with orderedTree := []}
  let n::packet := w.orderedTree | none
  let visits ← decodeCompleteVisitTree509 (packet.take n)
  let names ← parseNamedModes509 (packet.drop n)
  pure ⟨visits,⟨value,names⟩⟩

theorem selected_packets_roundtrip_using_only_the_old_three_nat_fields509
    (k : G07Key508) (w : CataloguedSelectedWire509) :
    decodeSelectedPackets509 k (encodeSelectedPackets509 k w) = some w := by
  have oldFields : {encodeSelectedPackets509 k w with orderedTree := []} =
      encodeValuePaths508 (valueProjectionOfKey509 k) w.sources.endpoints := rfl
  simp only [decodeSelectedPackets509,oldFields,value_paths_roundtrip_with_the_original_locator508]
  cases w with
  | mk visits source =>
    cases source
    simp [encodeSelectedPackets509,visit_tree_flat_code_roundtrips509,
      encoded_named_modes_roundtrip_in_the_same_order509]

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
