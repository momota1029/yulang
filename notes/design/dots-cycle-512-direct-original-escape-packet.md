# C512: compute the exact same sparse escape wire directly from the original rows

The previous C511 experimental producer already avoided a dense integer range, but used a folded snapshot to supply rank preflight, classification and name ordering. Build the mixed finite bounds/structural tables once from the original edge lists. Keep the historical ordering of actual names, the attained rank compaction and palette lookup; define these directly from the original data. Prove the whole wire is identical to C511 on every original snapshot, not just that its verification Boolean agrees. Full C415 wrapper is considered only after this exact individual producer theorem. Devices that choose native candidates or apply output rows remain outside the experiment.

The support pool may be seeded by any natural anchor: every real structural edge is already covered by actual row names and relevant bound generators. Thus a single directed and structural table can supply all four old C415 site queries; each site retains its exact original name order for its final certificate. The result compared is the entire option-valued wire, so equality also preserves rejection and compact internal table contents.

## Timing qualification: sharing this closure representation was slower on the fixture

The older actual-name sparse producer and the shared-original variant were measured in alternating order, nine trials per nominal padding with offsets cycling through 0, 1, 2. The timer includes accepted packet construction and its final guard. Lean 4.35.0, one runtime thread, `lean --run`; operational CPU noise and compiler evaluation are not modeled. Matching checksums below reflect the theorem that the complete packets, including widths and all fields, agree. The shared-original function representation was slower at every point sampled (about 129–133 ms versus 78–81 ms). Avoid making it the default on this evidence. The earlier dense-vs-sparse measurements are separate.

```text
padding previous_sparse_ns shared_original_ns sparse_checksum shared_checksum
16 78434538 129174600 396 396
observations 16: [80323280, 77479951, 78434538, 77681244, 77791579, 77161691, 78470281, 79599139, 78440356] / [128082777, 127800001, 130324090, 129174600, 129344526, 128951074, 129138516, 170830483, 151275577]
256 79126538 130219623 396 396
observations 256: [77351137, 77140370, 79577006, 79126538, 78947409, 79529836, 77891260, 79258487, 101485349] / [128369398, 128567797, 129206127, 129389985, 131216162, 130219623, 132374115, 130951754, 138457148]
4096 81064175 133341681 396 396
observations 4096: [81381641, 81064175, 80083108, 81105947, 80115387, 80802861, 81075551, 80880958, 82319293] / [135783595, 136588466, 132743971, 131799911, 135261589, 132392714, 132622198, 133341681, 149514102]
65536 78616371 131410311 396 396
observations 65536: [80140594, 78165593, 78269448, 78616371, 78655029, 77840083, 78063088, 78787598, 79358908] / [131938396, 130747233, 131859346, 131410311, 135068635, 130073079, 130047049, 132227210, 130548815]

```

Reproduce with the verified modules on the search path and `LEAN_NUM_THREADS=1 lean --trust=0 -DwarningAsError=true -j 1 --run Shared.lean`; harness:

```lean
import Yulang.GeneralDeclarativeI65I74G07SharedC415Fixture512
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
  IO.println "padding previous_sparse_ns shared_original_ns sparse_checksum shared_checksum"
  for pad in [16,256,4096,65536] do
    let mut prior : List Nat := []
    let mut shared : List Nat := []
    let mut sums := (0,0)
    for j in List.range 9 do
      let n := pad+(j%3)
      let ((p,pc),(s,sc)) ←
        if j % 2 = 0 then do
          let x ← sampleShared512 paddedSparseC415Widths512 n
          let y ← sampleShared512 paddedSharedC415Widths512 n
          pure (x,y)
        else do
          let y ← sampleShared512 paddedSharedC415Widths512 n
          let x ← sampleShared512 paddedSparseC415Widths512 n
          pure (x,y)
      if pc ≠ sc then throw (IO.userError "exact widths no longer match")
      prior := p::prior
      shared := s::shared
      sums := (sums.1+pc,sums.2+sc)
    IO.println s!"{pad} {medShared512 prior} {medShared512 shared} {sums.1} {sums.2}"
    IO.println s!"observations {pad}: {repr prior.reverse} / {repr shared.reverse}"
```
