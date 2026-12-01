# C513: store the original raw alias equivalence by representative, not by ordered pairs

Start with the exact existing raw alias graph, not mixed historical reach. For each actual alias-pool name choose the first name in its equivalence class from the existing pool. Outside the pool only equality is possible, and lookup may fall back to that name itself. Prove that two names are raw aliases exactly when the stored representatives agree. The returned finite address/representative table has one entry per distinct name, even when the original pair relation is a full square. This does not bound the temporary construction if it first computes a materialized closure, does not compress the directed historical bound relation, and does not imply byte or RSS savings. Thread it through a separate exact reader only if the whole replay result can be compared.

At the original raw layer, factor the site reader through an exact alias callback. The finite-site pool, literal shape children and quantification over the original demand arguments are unchanged. The historical mixed rank computation must remain a separate data path. A reader that only changes representations should return the exact old dependent source, not just the same accepted Boolean.

## Retained output versus measured complete C415 construction

The stored original raw alias table has 18 address/representative rows at 16 connected alias edges, compared to 290 ordered raw alias pairs; the distinct historical bound table still has 289 pairs. The previous construction of representative data here still makes a temporary raw alias pair closure. Even where alias representations differ, the complete emitted C415 option (wire or rejection) is exactly unchanged.

Five alternating trials per point, Lean 4.35.0 single runtime thread, same connected authored family, matched width checksums, includes full packet construction and replay guard on both paths. This first representative construction has no consistent large timing advantage (about 709 vs 706 ms at 16 edges). Does not measure RSS or a compiled/default runtime.

```text
chain_rows dua_pair_ns representative_ns checksum
0 1396240 1474708 44
observations 0: [3904752, 1618304, 1358964, 1396240, 1305033] / [1586926, 1495379, 1474708, 1446926, 1400646]
widths 0: some [(5, 6), (5, 6), (5, 6), (5, 6)]
stored 0: some { originalRawAliasPairs := 1,
  historicalBoundPairs := 0,
  historicalShapePairs := 3,
  allPacketEntries := 20,
  allPaletteSlots := 24 }
representatives 0: 1
4 11886366 11503331 60
observations 4: [11886366, 11873867, 18847576, 12004374, 11331843] / [11004571, 11295058, 11818283, 11955712, 11503331]
widths 4: some [(9, 6), (9, 6), (9, 6), (9, 6)]
stored 4: some { originalRawAliasPairs := 26,
  historicalBoundPairs := 25,
  historicalShapePairs := 3,
  allPacketEntries := 36,
  allPaletteSlots := 24 }
representatives 4: 6
8 65395052 63819041 76
observations 8: [65819539, 65395052, 64687207, 65232307, 66070518] / [63027791, 63045869, 64121465, 63819041, 63863118]
widths 8: some [(13, 6), (13, 6), (13, 6), (13, 6)]
stored 8: some { originalRawAliasPairs := 82,
  historicalBoundPairs := 81,
  historicalShapePairs := 3,
  allPacketEntries := 52,
  allPaletteSlots := 24 }
representatives 8: 10
12 241000741 233855513 92
observations 12: [255444719, 249224794, 241000741, 239915370, 237922793] / [243159913, 289795211, 233736755, 233366137, 233855513]
widths 12: some [(17, 6), (17, 6), (17, 6), (17, 6)]
stored 12: some { originalRawAliasPairs := 170,
  historicalBoundPairs := 169,
  historicalShapePairs := 3,
  allPacketEntries := 68,
  allPaletteSlots := 24 }
representatives 12: 14
16 709444468 705587821 108
observations 16: [710987344, 707858249, 728856597, 706937237, 709444468] / [695015262, 698404331, 705817744, 727908863, 705587821]
widths 16: some [(21, 6), (21, 6), (21, 6), (21, 6)]
stored 16: some { originalRawAliasPairs := 290,
  historicalBoundPairs := 289,
  historicalShapePairs := 3,
  allPacketEntries := 84,
  allPaletteSlots := 24 }
representatives 16: 18
```

With the verified modules on the Lean search path, reproduce using `LEAN_NUM_THREADS=1 lean --trust=0 -DwarningAsError=true -j 1 --run Representatives.lean`.

```lean
import Yulang.GeneralDeclarativeI65I74G07RepresentativeC415Packet513
open Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open Yulang.GeneralDeclarativeI65.I72.ResidualScope508.LegacyFixture511

def trimWidthStats512 (widths : List (Nat × Nat)) : Nat :=
  widths.foldl (fun n pair => n+pair.1+pair.2) 0

def trimSample512 (f : Nat → Option (List (Nat × Nat))) (n : Nat) : IO (Nat × Nat) := do
  let start ← IO.monoNanosNow
  match (f n).map trimWidthStats512 with
  | none => throw (IO.userError "expected authored packet")
  | some checksum =>
    let finish ← IO.monoNanosNow
    pure (finish-start,checksum)

def trimMed512 (xs : List Nat) : Nat := (xs.mergeSort (·≤·))[xs.length/2]?.getD 0

def baselineDualOnConnectedForBench513 := dualOnConnected513

def main (args : List String) : IO Unit := do
  let pts : List Nat := match args[0]?.bind String.toNat? with
    | some n => [n]
    | none => [0,4,8,12,16]
  IO.println "chain_rows dua_pair_ns representative_ns checksum"
  for n in pts do
    let mut stock : List Nat := []
    let mut trimmed : List Nat := []
    let mut digest := 0
    for j in List.range 5 do
      let ((a,c),(b,d)) ←
        if j % 2 = 0 then do
          let m ← trimSample512 baselineDualOnConnectedForBench513 n
          let t ← trimSample512 representativeOnConnected513 n
          pure (m,t)
        else do
          let t ← trimSample512 representativeOnConnected513 n
          let m ← trimSample512 baselineDualOnConnectedForBench513 n
          pure (m,t)
      if c ≠ d then throw (IO.userError "packet widths differ")
      stock := a::stock
      trimmed := b::trimmed
      digest := c
    IO.println s!"{n} {trimMed512 stock} {trimMed512 trimmed} {digest}"
    IO.println s!"observations {n}: {repr stock.reverse} / {repr trimmed.reverse}"
    IO.println s!"widths {n}: {repr (representativeOnConnected513 n)}"
    IO.println s!"stored {n}: {repr (countedConnectedTables513 n)}"
    IO.println s!"representatives {n}: {(materializedRawAliasRepresentativeTable513 (connectedPaddedOrdinary513 n)).addresses.length}"
```
