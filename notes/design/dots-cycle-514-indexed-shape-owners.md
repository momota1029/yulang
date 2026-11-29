# C514: index only actual structural children by exact owner class

Project each literal shape row to its actual owner-class key and each written child to an edge. Group these rows into adjacency lists retaining precisely the old order and multiplicity. A query's labels are independently proved equal to old raw aliases or old mixed aliases, respectively; the index is cached once per snapshot rather than scanning every ordinary equation for each source. Keep the original raw finite pool guard via an exact membership index. Prove local trace and whole guarded packet equality; no behavior change at open where scopes.

Order and multiplicity are exact, not just a set equality of children. Both original raw and mixed shape indices remain separate. On the typed depth-1024 raw-site control, unindexed literal-child scan about 1.285 s versus indexed owners about 123 ms, including index preparation. With the much smaller selected structural shape of the two-ring C415 fixture, the end-to-end difference is smaller (e.g. 3.63 vs 3.18 ms at rings 8). Measure Lean only, five alternating observations. The full packet comparison uses universal proved equality as the output assertion; the local timing harness also checks the success bit on each sample.

## shape raw timing (ns)

```text
32 scan 1484012 indexed 302215
raw [1967560, 1484012, 1488119, 1450883, 1387017] / [432911, 326221, 287753, 297047, 302215]
64 scan 5268607 indexed 792803
raw [5728329, 5223429, 5268607, 5501436, 5231551] / [800925, 792803, 789728, 791131, 884070]
128 scan 21648191 indexed 2469045
raw [21648191, 24857150, 21731045, 20562799, 20415707] / [2429897, 2425379, 2482475, 2556676, 2469045]
256 scan 81874457 indexed 8676384
raw [83111387, 81479733, 81400854, 81874457, 83685232] / [8676384, 8666439, 8720120, 8377034, 9084028]
512 scan 334303274 indexed 33066110
raw [351804186, 334303274, 332471749, 330397788, 337504692] / [32486248, 33222426, 33459563, 33066110, 32028039]
1024 scan 1285059792 indexed 122887104
raw [1348975781, 1273315429, 1286851284, 1285059792, 1259395723] / [128072355, 123240414, 122887104, 121099242, 119714814]
```

## packet raw timing (ns)

```text
0 scan 1534067 indexed 1338763
raw [4111673, 1384753, 1424742, 1642921, 1534067] / [1423781, 1278243, 1228537, 1346836, 1338763]
4 scan 2520481 indexed 2122332
raw [2662694, 2696546, 2385658, 2520481, 2386219] / [2333099, 2073649, 2122332, 2748283, 2096423]
8 scan 3626865 indexed 3184820
raw [3614196, 3567014, 3810000, 3626865, 3634677] / [3247695, 3156757, 3289186, 2924208, 3184820]
16 scan 6576420 indexed 5790037
raw [6632895, 6420255, 5840644, 9474579, 6576420] / [5790037, 5582055, 5876568, 5757449, 6260476]
24 scan 9775811 indexed 8919454
raw [13969350, 9651274, 10215834, 9775811, 9268890] / [8892894, 8919454, 9349632, 8604410, 10537047]
32 scan 13678601 indexed 12812087
raw [14271454, 14631745, 13129046, 13677330, 13678601] / [12812087, 13444249, 12603945, 12543254, 14662020]
```

## Harness

```lean
import Yulang.GeneralDeclarativeI65I74G07IndexedShapeC415Packet514
open Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open Yulang.GeneralDeclarativeI65.I72.ResidualScope508.LegacyFixture511

def stageSample514 (run : Unit → Bool) : IO Nat := do
  let st ← IO.monoNanosNow
  if !run () then throw (IO.userError "unexpected result")
  let ed ← IO.monoNanosNow
  pure (ed-st)

def stageMedian514 (t : List Nat) := ((t.mergeSort (·≤·))[t.length/2]?).getD 0

def labelShapeOwner514 (n : Nat) : Nat := n

def main (args : List String) : IO Unit := do
  let isPacket := args[0]? = some "packet"
  let sizes : List Nat := if isPacket then [0,4,8,16,24,32] else [32,64,128,256,512,1024]
  for n in sizes do
    let s := typedNestedStructuralRows514 n
    let a := fun () => !originalRawStructuralWorklistBit514 s (fun x y => x == y) n
    let b := fun () => !rawSiteWithIndexedShapes514 s labelShapeOwner514
      (shapeOwnerAdjacency514 s labelShapeOwner514) n
    let some p := authoredTwoRingsC415514 n | throw (IO.userError "typed packet source unavailable")
    let old := if isPacket then (fun () => (computeC415OnDemandDirected514 p).isSome) else a
    let new := if isPacket then (fun () => (computeC415WithIndexedShapeOwners514 p).isSome) else b
    let mut prior := []
    let mut index := []
    for trial in List.range 5 do
      if trial % 2 = 0 then
        prior := (← stageSample514 old)::prior
        index := (← stageSample514 new)::index
      else
        index := (← stageSample514 new)::index
        prior := (← stageSample514 old)::prior
    IO.println s!"{n} scan {stageMedian514 prior} indexed {stageMedian514 index}"
    IO.println s!"raw {repr prior.reverse} / {repr index.reverse}"
```
