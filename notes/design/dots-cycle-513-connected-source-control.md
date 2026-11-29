# C513: benchmark and verify a genuinely connected typed control

Reuse the exact C512 authored record, with one real parent and one real separate-role residual where request. Add a linked chain of written variable rows beginning at the original int field; every additional name shares its ordinary int value. This is different from both isolated reflexive aliases and a disconnected alias chain. Show the original fitting assignment extends uniformly, and for each written edge the new name is connected to the original field in the old raw alias relation. Run independent replay and the precise dual producer equality. This is one authored fixture family and does not claim that the experimental producer is integrated into default Yulang execution.

## Measured fixture family

At pinned integration `581cd039ab71f3b115d881c661076596a314e5c6`, the Cargo workspace lists `chasa-recover`, `yu-syntax`, and `xtask`. The experiment below is the Lean-authored historical replay path, not a shipping/default Rust type-resolution call. Between the rank-only materialized producer and the C512 dual raw+rank producer, the returned historical packet is exactly equal for every problem. The kernel also reads back the actual occurrence [61,0] on a connected eight-edge control. A source really containing two clauses can be built, but is outside the specialized reader; this is not rejection by Yulang generally.

Five trials per 0/2/4 connected written alias rows alternate chronology and hold the high slot fixed. The control's first added row touches the actual int field, whose ordinary type stays int throughout the chain. The counter reports retained raw alias pair entries, their distinct historical bound and shape pair lists, and separately the four packet ranks/palettes. These counters do not measure allocations or RSS. Process start/import/printing are outside each timing interval. Lean 4.35.0 `lean --run`, one runtime thread. Both invocation exit codes 0.

```text
chain_rows old_rank_only_ns both_raw_and_rank_pairs_ns checksum
0 7946863 1409861 44
observations 0: [11373708, 7946863, 7672331, 9766961, 7059599] / [1595019, 1409861, 1487648, 1359645, 1334087]
widths 0: some [(5, 6), (5, 6), (5, 6), (5, 6)]
stored 0: some { originalRawAliasPairs := 1,
  historicalBoundPairs := 0,
  historicalShapePairs := 3,
  allPacketEntries := 20,
  allPaletteSlots := 24 }
2 150942343 4134459 52
observations 2: [155011043, 150942343, 157883283, 146758179, 149879273] / [3852215, 4732318, 4134459, 3920938, 4529402]
widths 2: some [(7, 6), (7, 6), (7, 6), (7, 6)]
stored 2: some { originalRawAliasPairs := 10,
  historicalBoundPairs := 9,
  historicalShapePairs := 3,
  allPacketEntries := 28,
  allPaletteSlots := 24 }
4 813136813 11576735 60
observations 4: [813136813, 814653631, 830860400, 799694872, 793646121] / [11594496, 12269850, 10906885, 10752835, 11576735]
widths 4: some [(9, 6), (9, 6), (9, 6), (9, 6)]
stored 4: some { originalRawAliasPairs := 26,
  historicalBoundPairs := 25,
  historicalShapePairs := 3,
  allPacketEntries := 36,
  allPaletteSlots := 24 }
```

## Wider points, optimized version only

The wider 8/12/16/24-row measurements have no matched older comparison. Three trials per point, counts included; actual connected support still matters despite a fixed high numeric slot.

```text
extra_names optimized_only_ns checksum
8 62908368 76
observations 8: [65815184, 62847888, 62908368]
widths 8: some [(13, 6), (13, 6), (13, 6), (13, 6)]
stored 8: some { originalRawAliasPairs := 82,
  historicalBoundPairs := 81,
  historicalShapePairs := 3,
  allPacketEntries := 52,
  allPaletteSlots := 24 }
12 242177825 92
observations 12: [242177825, 240940547, 243468653]
widths 12: some [(17, 6), (17, 6), (17, 6), (17, 6)]
stored 12: some { originalRawAliasPairs := 170,
  historicalBoundPairs := 169,
  historicalShapePairs := 3,
  allPacketEntries := 68,
  allPaletteSlots := 24 }
16 720680503 108
observations 16: [697614680, 738823752, 720680503]
widths 16: some [(21, 6), (21, 6), (21, 6), (21, 6)]
stored 16: some { originalRawAliasPairs := 290,
  historicalBoundPairs := 289,
  historicalShapePairs := 3,
  allPacketEntries := 84,
  allPaletteSlots := 24 }
24 3644121807 140
observations 24: [3623011920, 3663976804, 3644121807]
widths 24: some [(29, 6), (29, 6), (29, 6), (29, 6)]
stored 24: some { originalRawAliasPairs := 626,
  historicalBoundPairs := 625,
  historicalShapePairs := 3,
  allPacketEntries := 116,
  allPaletteSlots := 24 }
```

With verified imports, the harness runs as `LEAN_NUM_THREADS=1 lean --trust=0 -DwarningAsError=true -j 1 --run Connected.lean` (or `ConnectedWide.lean`).

### Connected.lean

```lean
import Yulang.GeneralDeclarativeI65I74G07ConnectedAuthoredControls513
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

def main (args : List String) : IO Unit := do
  let pts : List Nat := match args[0]?.bind String.toNat? with
    | some n => [n]
    | none => [0,2,4]
  IO.println "chain_rows old_rank_only_ns both_raw_and_rank_pairs_ns checksum"
  for n in pts do
    let mut stock : List Nat := []
    let mut trimmed : List Nat := []
    let mut digest := 0
    for j in List.range 5 do
      let ((a,c),(b,d)) ←
        if j % 2 = 0 then do
          let m ← trimSample512 rankOnlyOnConnected513 n
          let t ← trimSample512 dualOnConnected513 n
          pure (m,t)
        else do
          let t ← trimSample512 dualOnConnected513 n
          let m ← trimSample512 rankOnlyOnConnected513 n
          pure (m,t)
      if c ≠ d then throw (IO.userError "packet widths differ")
      stock := a::stock
      trimmed := b::trimmed
      digest := c
    IO.println s!"{n} {trimMed512 stock} {trimMed512 trimmed} {digest}"
    IO.println s!"observations {n}: {repr stock.reverse} / {repr trimmed.reverse}"
    IO.println s!"widths {n}: {repr (dualOnConnected513 n)}"
    IO.println s!"stored {n}: {repr (countedConnectedTables513 n)}"
```

### ConnectedWide.lean

```lean
import Yulang.GeneralDeclarativeI65I74G07ConnectedAuthoredControls513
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

def main : IO Unit := do
  IO.println "extra_names optimized_only_ns checksum"
  for n in [8,12,16,24] do
    let mut times : List Nat := []
    let mut expected := 0
    for _ in List.range 3 do
      let (t,c) ← trimSample512 dualOnConnected513 n
      times := t::times
      expected := c
    IO.println s!"{n} {trimMed512 times} {expected}"
    IO.println s!"observations {n}: {repr times.reverse}"
    IO.println s!"widths {n}: {repr (dualOnConnected513 n)}"
    IO.println s!"stored {n}: {repr (countedConnectedTables513 n)}"
```
