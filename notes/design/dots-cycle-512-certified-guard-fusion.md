# C512: fuse an experimental final replay guard only when it is proved redundant

The existing C415 pipeline discovers a certified original source, computes the old literal row addresses and the exact four sparse rank certificates, then defensively replays them before returning the wire. Characterize the success branch before the last Boolean check. Prove that every successful candidate from precisely these certified producers replays to the identical original source object, using the old checked reader and not a fresh semantic admission rule. Only then erase the duplicate final replay from an alternate experimental producer and prove exact equality of all wires and all failures to its guarded counterpart. The ordinary/default checker, original raw precedence and external packet verification keep their guards.

## Timing: no consistent additional speedup from this fusion on the padded fixture

The two explicitly materialized producers return identical entire packets. Nine alternating trials per point, same original problem, same width checksums, original sparse replay retained for independent use. The measured medians differed only slightly (about 7.0–8.1 ms for both), with mixed direction. Unlike explicit pair storage itself, this optional optimization should not be presented as a speedup on the current evidence. Lean 4.35.0 single runtime thread, `lean --run`; the measurement excludes process start, import and printing. Exit 0.

```text
padding materialized_ns proved_fused_ns materialized_checksum fused_checksum
16 7279474 7015406 396 396
observations 16: [9449590, 7190189, 7285092, 7760687, 7461718, 7019682, 7279474, 7061806, 7180555] / [6926472, 7015406, 7049799, 7033092, 6972112, 6934034, 7538714, 6896627, 7381627]
256 7262459 7320376 396 396
observations 256: [7469219, 7018522, 7244111, 7529269, 7230250, 7477681, 7234326, 7664572, 7262459] / [7359233, 7097058, 6869837, 7405133, 7477672, 7202328, 7320376, 7988521, 7235688]
4096 7463190 7387576 396 396
observations 4096: [7697193, 7082337, 7658674, 7164050, 7459515, 7844613, 7463190, 7897122, 7260034] / [7495960, 7292162, 7387576, 7225963, 7631784, 7488427, 7394958, 7247315, 7111722]
65536 7970213 8059668 396 396
observations 65536: [7239093, 7970213, 7331662, 13400319, 8380420, 7752476, 8434862, 7857914, 9642158] / [7113433, 8118596, 7614068, 16391325, 7305974, 8137746, 8059668, 8576886, 7868290]

```

With the verified modules on the search path, run `LEAN_NUM_THREADS=1 lean --trust=0 -DwarningAsError=true -j 1 --run Fused.lean` using this harness:

```lean
import Yulang.GeneralDeclarativeI65I74G07FusedC415Fixture512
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
  IO.println "padding materialized_ns proved_fused_ns materialized_checksum fused_checksum"
  for pad in [16,256,4096,65536] do
    let mut prior : List Nat := []
    let mut shared : List Nat := []
    let mut sums := (0,0)
    for j in List.range 9 do
      let n := pad+(j%3)
      let ((p,pc),(s,sc)) ←
        if j % 2 = 0 then do
          let x ← sampleShared512 paddedMaterializedC415Widths512 n
          let y ← sampleShared512 paddedFusedC415Widths512 n
          pure (x,y)
        else do
          let y ← sampleShared512 paddedFusedC415Widths512 n
          let x ← sampleShared512 paddedMaterializedC415Widths512 n
          pure (x,y)
      if pc ≠ sc then throw (IO.userError "exact widths no longer match")
      prior := p::prior
      shared := s::shared
      sums := (sums.1+pc,sums.2+sc)
    IO.println s!"{pad} {medShared512 prior} {medShared512 shared} {sums.1} {sums.2}"
    IO.println s!"observations {pad}: {repr prior.reverse} / {repr shared.reverse}"
```
