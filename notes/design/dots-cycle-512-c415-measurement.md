# C512: dense vs. actual-name sparse C415 measurement

## What was measured

Both wrappers build the same historical authored two-field C415 problem and compute an accepted certificate, including the maker's final replay guard. The only changing input is one disconnected self equation `(padding + 4) = (padding + 4)`. C512 separately proves that the fully replayed option values of the two makers are equal for every historical problem, not just that the benchmark returns the same small digest. An ordinary fitting assignment exists for every padded example.

Clock: `IO.monoNanosNow` around construction and traversal of the four certificates into a Nat checksum; it excludes module import, Lean process start, and printing. The five input paddings per nominal value N were N, N+1, N+2, N, N+1. One run groups five dense then five sparse samples; a second interleaves sparse first with dense on the same input. Input data and checksum amounts are matched across runs; the certificate checksum intentionally differs between representations because their list lengths differ. Each outer certificate still has four gates. Running the old dense path at nominal 4096 was not attempted. Both measurement invocations exited 0.

Lean 4.35.0, `--trust=0 -DwarningAsError=true -j 1`, one Lean runtime thread, `lean --run`; shared cloud machine. These are wall-clock observations on one small authored family, not a memory profile, asymptotic runtime bound, proof of improvement for growing numbers of actual rows, or observation of the original Yulang runtime. The table width is a kernel-observed structural measurement. Default selection was not changed.

## Primary run

```text
padding dense_ns sparse_ns dense_checksum sparse_checksum
16 245972083 79494856 912 220
observations 16: [237119239, 245972083, 256769499, 237101614, 248580874] / [84546437, 93394224, 79208293, 79494856, 76861668]
widths 16: some [(21, 23), (21, 23), (21, 23), (21, 23)] / some [(5, 6), (5, 6), (5, 6), (5, 6)]
32 441194345 78649078 1552 220
observations 32: [426640772, 439377314, 453109630, 441194345, 444093428] / [78855410, 78522387, 78649078, 79355296, 78370768]
widths 32: some [(37, 39), (37, 39), (37, 39), (37, 39)] / some [(5, 6), (5, 6), (5, 6), (5, 6)]
64 860741145 84601409 2832 220
observations 64: [860741145, 859916908, 862180624, 900113626, 850414812] / [92614931, 84601409, 85544575, 81109030, 81740517]
widths 64: some [(69, 71), (69, 71), (69, 71), (69, 71)] / some [(5, 6), (5, 6), (5, 6), (5, 6)]
128 1831226872 75752797 5392 220
observations 128: [1817697667, 1822812218, 1831226872, 1837847113, 1837549752] / [78698815, 77487444, 75752797, 75669656, 75040767]
widths 128: some [(133, 135), (133, 135), (133, 135), (133, 135)] / some [(5, 6), (5, 6), (5, 6), (5, 6)]
256 4444180575 80510173 10512 220
observations 256: [4385129702, 4539428503, 4444180575, 4517676603, 4442659592] / [82757042, 79489519, 80510173, 80908470, 79818841]
widths 256: some [(261, 263), (261, 263), (261, 263), (261, 263)] / some [(5, 6), (5, 6), (5, 6), (5, 6)]
4096 unavailable 76587412 unavailable 220
widths 4096: not timed / some [(5, 6), (5, 6), (5, 6), (5, 6)]
```

## Interleaved run in opposite order

```text
padding sparse_ns dense_ns sparse_checksum dense_checksum
16 79379624 247562909 220 912
observations 16: [79868379, 79379624, 76113491, 78750377, 82836114] / [237158814, 247562909, 259810493, 240805584, 248029462]
64 79874589 893220766 220 2832
observations 64: [77523242, 79874589, 82152085, 113003095, 77570100] / [880377986, 902898079, 900298348, 891036302, 893220766]
256 82409931 4483271311 220 10512
observations 256: [84225163, 78405872, 79300656, 83807396, 82409931] / [4470368968, 4483271311, 4714154138, 4496673841, 4387206547]
```

## Harness

With the verified modules on Lean's search path, `LEAN_NUM_THREADS=1 lean --trust=0 -DwarningAsError=true -j 1 --run Measure.lean 5` runs the primary series. Use the same command with `Reverse.lean` and no sample-count argument for the interleaved series. Timings will vary across machines. The harness is not part of production code or the proof audit.

### Measure.lean

```lean
import Yulang.GeneralDeclarativeI65I74G07PaddedAuthoredC415Fixture512

open Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open Yulang.GeneralDeclarativeI65.I72.ResidualScope508.LegacyFixture511

def summarize (widths : List (Nat × Nat)) : Nat :=
  widths.foldl (fun n pair => n + pair.1 + pair.2) 0

def timed (bench : Nat → Option (List (Nat × Nat))) (base reps : Nat) : IO (List Nat × Nat) := do
  let mut times : List Nat := []
  let mut check := 0
  for i in List.range reps do
    let start ← IO.monoNanosNow
    let widths := bench (base + (i % 3))
    let now := widths.map summarize
    match now with
    | none => throw (IO.userError "authored fixture no longer produces a packet")
    | some code => check := check + code
    let finish ← IO.monoNanosNow
    times := (finish - start) :: times
  pure (times.reverse,check)

def score (times : List Nat) : Nat :=
  (times.mergeSort (· ≤ ·))[times.length / 2]?.getD 0

def main (args : List String) : IO Unit := do
  let reps := (args.head?.bind String.toNat?).getD 9
  let points : List Nat := match args[1]?.bind String.toNat? with
    | some one => [one]
    | none => if reps = 1 then [16,32] else [16,32,64,128,256]
  IO.println "padding dense_ns sparse_ns dense_checksum sparse_checksum"
  for pad in points do
    let (d,dc) ← timed paddedDenseC415Widths512 pad reps
    let (s,sc) ← timed paddedSparseC415Widths512 pad reps
    IO.println s!"{pad} {score d} {score s} {dc} {sc}"
    IO.println s!"observations {pad}: {repr d} / {repr s}"
    IO.println s!"widths {pad}: {repr (paddedDenseC415Widths512 pad)} / {repr (paddedSparseC415Widths512 pad)}"
  let (times,check) ← timed paddedSparseC415Widths512 4096 reps
  IO.println s!"4096 unavailable {score times} unavailable {check}"
  IO.println s!"widths 4096: not timed / {repr (paddedSparseC415Widths512 4096)}"
```

### Reverse.lean

```lean
import Yulang.GeneralDeclarativeI65I74G07PaddedAuthoredC415Fixture512
open Yulang.GeneralDeclarativeI65.I72.ResidualScope508.LegacyFixture511

def summarizeReverse (widths : List (Nat × Nat)) : Nat :=
  widths.foldl (fun n pair => n + pair.1 + pair.2) 0

def sleepFreeSampleReverse (f : Nat → Option (List (Nat × Nat))) (n : Nat) : IO (Nat × Nat) := do
  let start ← IO.monoNanosNow
  match (f n).map summarizeReverse with
  | none => throw (IO.userError "missing result")
  | some check =>
    let nows ← IO.monoNanosNow
    pure (nows-start,check)

def medReverse (vals : List Nat) : Nat :=
  (vals.mergeSort (· ≤ ·))[vals.length / 2]?.getD 0

def main : IO Unit := do
  IO.println "padding sparse_ns dense_ns sparse_checksum dense_checksum"
  for pad in [16,64,256] do
    let mut sp : List Nat := []
    let mut ds : List Nat := []
    let mut sums := (0,0)
    for j in List.range 5 do
      let (s,sc) ← sleepFreeSampleReverse paddedSparseC415Widths512 (pad+(j%3))
      let (d,dc) ← sleepFreeSampleReverse paddedDenseC415Widths512 (pad+(j%3))
      sp := s::sp
      ds := d::ds
      sums := (sums.1+sc,sums.2+dc)
    IO.println s!"{pad} {medReverse sp} {medReverse ds} {sums.1} {sums.2}"
    IO.println s!"observations {pad}: {repr sp.reverse} / {repr ds.reverse}"
```
