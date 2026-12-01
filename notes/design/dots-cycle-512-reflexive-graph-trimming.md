# C512: remove reflexive literal aliases from internal graph construction only

Treat an equation X = X as logically inert, not as absent authored source. Filtering such rows for graph construction must preserve every ordinary fitting model, mixed directed reachability and the literal structural view, even when many such rows occur. At the source producer, keep the full original rows for row-addressing and the exact old historical name ordering, so even packet sizes and contents stay the same. Compare each computed graph observation and then the entire packet. Any timings compare identical packets; do not change the default or external packet replayer.

## Finite timing boundary

The broad comparison extending to extra name counts 8, 12 and 16 hit the 160-second cap (exit 124, no retained output). Independently rerun bounded points, alternating order and five samples per implementation, all exit 0. Actual widths are printed. Trimming just the auxiliary rank graph provides modest changes here, not a broad performance claim.

```text
extra_names original_table_ns trimmed_table_ns checksum
0 7137829 6930848 44
observations 0: [9029245, 7519313, 7087875, 7137829, 7033411] / [6884238, 7057959, 6866401, 7080272, 6930848]
widths 0: some [(5, 6), (5, 6), (5, 6), (5, 6)]
extra_names original_table_ns trimmed_table_ns checksum
2 69744001 67640408 60
observations 2: [73611050, 69331592, 70544577, 69626696, 69744001] / [68667372, 66601434, 67640408, 69098771, 67404763]
widths 2: some [(7, 8), (7, 8), (7, 8), (7, 8)]
extra_names original_table_ns trimmed_table_ns checksum
4 377949893 367717954 76
observations 4: [384717139, 358713877, 357832440, 377949893, 441111146] / [379322353, 388804514, 367717954, 365826963, 351430843]
widths 4: some [(9, 10), (9, 10), (9, 10), (9, 10)]
```

A separate five-sample phase probe excluded imports; its discovery column includes constructing the same authored Problem, the graph column includes constructing the same raw rows and forcing the lengths of the materialized pair data, and the whole column forces the complete accepted wire's width checksum. These overlapping counters are separate invocations, not additive profiler calls. At four extra names discovery was about 353 ms of the approximately 372 ms whole comparison, while preparing and touching the rank pair graph alone was about 2.3 ms. This motivates looking at the original raw read (not replacing it by mixed historical rank checks).

```text
extra_names discovery_ns materialized_graph_ns whole_producer_ns
0 6043144 346211 7037892
checks 0 20 50 220
samples 0: [7391846, 6043144, 5965207, 6115583, 5856672] / [513905, 346211, 319481, 316917, 379232] / [7467299, 7037892, 7102479, 6979855, 7022880]
2 63558296 920136 67972932
checks 2 20 70 300
samples 2: [63342281, 72722090, 64226784, 63558296, 63110111] / [985986, 917863, 920136, 914828, 924352] / [68094730, 69263010, 67358350, 67898177, 67972932]
4 353141767 2272160 372274098
checks 4 20 90 380
samples 4: [353645314, 350346189, 353141767, 354778860, 350421382] / [2470449, 2252630, 2272160, 2282445, 2260472] / [370804005, 391906209, 372274098, 365381149, 382679508]
```

Reproduce the bounded points with verified imports and `LEAN_NUM_THREADS=1 lean --trust=0 -DwarningAsError=true -j 1 --run Trimmed.lean 0` (and separately arguments 2, 4). Use the same command with `Phases.lean` without an argument.

### Trimmed.lean

```lean
import Yulang.GeneralDeclarativeI65I74G07TrimmedOriginalC415512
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
    | none => [0,1,2,4,8,12,16]
  IO.println "extra_names original_table_ns trimmed_table_ns checksum"
  for n in pts do
    let mut stock : List Nat := []
    let mut trimmed : List Nat := []
    let mut digest := 0
    for j in List.range 5 do
      let ((a,c),(b,d)) ←
        if j % 2 = 0 then do
          let m ← trimSample512 materializedOnGrowingSupport512 n
          let t ← trimSample512 trimmedOnGrowingSupport512 n
          pure (m,t)
        else do
          let t ← trimSample512 trimmedOnGrowingSupport512 n
          let m ← trimSample512 materializedOnGrowingSupport512 n
          pure (m,t)
      if c ≠ d then throw (IO.userError "packet widths differ")
      stock := a::stock
      trimmed := b::trimmed
      digest := c
    IO.println s!"{n} {trimMed512 stock} {trimMed512 trimmed} {digest}"
    IO.println s!"observations {n}: {repr stock.reverse} / {repr trimmed.reverse}"
    IO.println s!"widths {n}: {repr (trimmedOnGrowingSupport512 n)}"
```

### Phases.lean

```lean
import Yulang.GeneralDeclarativeI65I74G07TrimmedOriginalC415512
open Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open Yulang.GeneralDeclarativeI65.I72.ResidualScope508.LegacyFixture511

def phaseSample512 (f : Nat → Nat) (i : Nat) : IO (Nat × Nat) := do
  let a ← IO.monoNanosNow
  let value := f i
  if value = 0 then throw (IO.userError "phase result missing")
  let b ← IO.monoNanosNow
  pure (b-a,value)

def phaseMedian512 (times : List Nat) : Nat :=
  (times.mergeSort (·≤·))[times.length/2]?.getD 0

def phaseRound512 (f : Nat → Nat) (n : Nat) : IO (Nat × List Nat × Nat) := do
  let mut samples := []
  let mut checksum := 0
  for _ in List.range 5 do
    let (ms,c) ← phaseSample512 f n
    samples := ms::samples
    checksum := checksum+c
  pure (phaseMedian512 samples,samples.reverse,checksum)

def discoverySignal512 (n : Nat) : Nat :=
  ((growingActualSupportProblem512 n).bind (fun p =>
    (discoverOldClosedSelection511 p).map fun v => v.rows.residual+1)).getD 0

def graphSignal512 (n : Nat) : Nat :=
  let s := appendMoreInertAliases512 (paddedOrdinary512 4096) n
  let table := buildMaterializedOriginalTables512 s 0
  1+table.points.length+table.boundPairs.length+table.tracePairs.length

def procedureSignal512 (n : Nat) : Nat :=
  (materializedOnGrowingSupport512 n).map (fun widths =>
    widths.foldl (fun acc pair => acc+pair.1+pair.2) 0) |>.getD 0

def main : IO Unit := do
  IO.println "extra_names discovery_ns materialized_graph_ns whole_producer_ns"
  for n in [0,2,4] do
    let (d,ds,dc) ← phaseRound512 discoverySignal512 n
    let (g,gs,gc) ← phaseRound512 graphSignal512 n
    let (p,ps,pc) ← phaseRound512 procedureSignal512 n
    IO.println s!"{n} {d} {g} {p}"
    IO.println s!"checks {n} {dc} {gc} {pc}"
    IO.println s!"samples {n}: {repr ds} / {repr gs} / {repr ps}"
```
