# C512: strict pair data for original-graph certificates

Treat the previous mixed-graph producers and replayers as reference executable functions. Build and store the finite bound pairs and structural pairs as ordinary strict fields before passing lookup functions to the four per-site producers. The read view must be pointwise and structurally identical to the already-proved shared table for every input and anchor; the full C415 packet computation must return exactly the same option and wire as C511. The runtime hypothesis (that storing pair data might avoid repeated work in partly applied functions) requires a measurement and does not follow from definitional equality. Do not change the default.

## Alternating comparison to the previously verified sparse producer

Both wrappers build exactly the same ordinary padded C415 source, compute four receipts, and run the final replay guard. The measurement samples nine trials at nominal padding N, cycling through N, N+1, N+2, alternating old and materialized evaluation order. Lean 4.35.0 interpreted `lean --run`, single runtime thread, imports and printing outside clock. The previous sparse producer took roughly 81–83 ms per call; explicitly materialized pair data took roughly 7.7–8.3 ms on this one family. That is about one order of magnitude on the fixture, not a guarantee on real programs or growing row counts. The earlier function-valued shared path was actually slower. Exit 0 and matching checksums.

```text
padding previous_sparse_ns materialized_original_ns sparse_checksum materialized_checksum
16 82132270 8228089 396 396
observations 16: [85881592, 82132270, 82307672, 79756978, 95588600, 84803636, 80906962, 79720202, 81654523] / [8600538, 8464473, 8107498, 7638244, 8322630, 8228089, 8363312, 7646787, 8147058]
256 80795355 8041750 396 396
observations 256: [80255576, 82224047, 83029345, 80795355, 80793001, 78916958, 80022256, 82309224, 83174272] / [8155601, 8135550, 8041750, 7969511, 8479336, 7945316, 8255480, 7816533, 8017634]
4096 80992970 7723733 396 396
observations 4096: [83343486, 80992970, 82221193, 80194423, 79101334, 82041163, 81616737, 78809977, 79646322] / [7790173, 7342892, 8284204, 7340428, 7597914, 7313707, 8349340, 8556742, 7723733]
65536 83206210 7995190 396 396
observations 65536: [81565620, 96331163, 83206210, 81737517, 84729124, 83806030, 81424568, 80494713, 83992469] / [7401019, 7543483, 7995190, 7691594, 9613487, 8072075, 8022720, 7661400, 8370392]

```

With the verified modules on the Lean search path, use `LEAN_NUM_THREADS=1 lean --trust=0 -DwarningAsError=true -j 1 --run Materialized.lean` with this harness:

```lean
import Yulang.GeneralDeclarativeI65I74G07MaterializedOriginalC415512
open Yulang.GeneralDeclarativeI65.I72.ResidualScope508.LegacyFixture511

def sharedBenchWidthSum512 (widths : List (Nat × Nat)) : Nat :=
  widths.foldl (fun n pair => n+pair.1+pair.2) 0

def sampleShared512 (f : Nat → Option (List (Nat × Nat))) (n : Nat) : IO (Nat × Nat) := do
  let start ← IO.monoNanosNow
  match (f n).map sharedBenchWidthSum512 with
  | none => throw (IO.userError "expected authored source packet")
  | some checksum =>
    let finish ← IO.monoNanosNow
    pure (finish-start,checksum)

def medShared512 (data : List Nat) : Nat :=
  (data.mergeSort (·≤·))[data.length / 2]?.getD 0

def main : IO Unit := do
  IO.println "padding previous_sparse_ns materialized_original_ns sparse_checksum materialized_checksum"
  for pad in [16,256,4096,65536] do
    let mut prior : List Nat := []
    let mut shared : List Nat := []
    let mut sums := (0,0)
    for j in List.range 9 do
      let n := pad+(j%3)
      let ((p,pc),(s,sc)) ←
        if j % 2 = 0 then do
          let x ← sampleShared512 paddedSparseC415Widths512 n
          let y ← sampleShared512 paddedMaterializedC415Widths512 n
          pure (x,y)
        else do
          let y ← sampleShared512 paddedMaterializedC415Widths512 n
          let x ← sampleShared512 paddedSparseC415Widths512 n
          pure (x,y)
      if pc ≠ sc then throw (IO.userError "exact widths no longer match")
      prior := p::prior
      shared := s::shared
      sums := (sums.1+pc,sums.2+sc)
    IO.println s!"{pad} {medShared512 prior} {medShared512 shared} {sums.1} {sums.2}"
    IO.println s!"observations {pad}: {repr prior.reverse} / {repr shared.reverse}"
```
