# C514: index visited names without changing exact traversal order

Encode the artificial start and each original name injectively. Keep exactly the same ordered pending stack and accumulated seen list as the proven relative worklist, with an extra tree that represents set membership in seen. Visiting a name inserts its encoding; skipping a present name does not consume capacity. Prove strict equality of the entire returned list for every callback/fuel, not just the same visited set. Only then use the index for structural visits and backward ranking, without changing the proven raw or historical semantics.

The seen lookup replacement is exact for any callback, fuel, and existing state with a correct visited index. After receiving the exact same ordered list, an any-test may scan only genuinely reached real vertices; the support proof shows no real reachable name was outside the original pool. Use this both for original raw and historical shape reach. Backward class-mask searches reuse the same indexed visited logic. Every final exact C415 Option equals the guarded legacy Option; every emitted packet replays the independently established original dependent where object. Existing default, guards, original rules, scope and frozen statements are not changed.

On the same actually typed nested shape at depth 1,024, with owner indices and indexed pool membership in both cases, list-only seen + old pool hit scan about 122 ms versus indexed seen + reached-only scan 9.58 ms. At depth 2,048: about 476 vs 24.5 ms. This is only the raw structural Bool probe; no overall memory conclusion follows.

Final matched C415 comparison includes packet construction and width checksum on every trial. Two 11-name directed cycles connected one-way: C513 median 1.507 s versus final C514 4.85 ms. The 25-interval acyclic chain: C513 3.430 s versus final C514 14.94 ms. The 16 reciprocal authored alias case: C513 91.76 ms versus final C514 1.81 ms. All Lean only and no claim about default or native speed. The separate no-global-cache vs cached comparison shows a wider acyclic tradeoff; final matched measurements do not include a comparable old wide point.

## shape raw timing (ns)

```text
32 owners 282665 visited 200892
raw [691028, 282665, 278940, 288955, 279360] / [237267, 200892, 184428, 263135, 177808]
64 owners 847875 visited 376495
raw [847875, 938401, 816808, 774193, 922226] / [376495, 360853, 365309, 383426, 454723]
128 owners 2445776 visited 762426
raw [2613678, 2438845, 2528821, 2421059, 2445776] / [762426, 763868, 766722, 755034, 744909]
256 owners 8338102 visited 1641998
raw [8638303, 8385162, 8338102, 8295177, 8315728] / [1679894, 1648648, 1640285, 1641998, 1616129]
512 owners 30717356 visited 3754443
raw [31220993, 30717356, 30542963, 30895714, 30697956] / [4006551, 3517477, 3625529, 3777287, 3754443]
1024 owners 122160368 visited 9578956
raw [118068740, 119437164, 134423894, 122391204, 122160368] / [9258505, 8478172, 10294542, 9578956, 11549028]
2048 owners 476191686 visited 24533911
raw [476191686, 463641650, 476784606, 483882389, 467842016] / [25345869, 24241558, 24089788, 25549868, 24533911]
```

## packet raw timing (ns)

```text
0 owners 1248189 visited 1166595
raw [5438730, 1248189, 1353217, 1228959, 1202329] / [1352887, 1166595, 1165854, 1181999, 1159965]
4 owners 2071194 visited 2001688
raw [2071194, 2110813, 1972856, 1993236, 2181851] / [1889519, 2048059, 2001688, 1984613, 2276525]
8 owners 2995593 visited 2787748
raw [3341115, 3104667, 2946868, 2995593, 2877864] / [2809921, 2787748, 2715058, 2865806, 2714317]
16 owners 5259958 visited 5105396
raw [5492681, 5395964, 5227009, 5259958, 5209361] / [5071132, 5131273, 5105396, 5173478, 4933294]
24 owners 8410005 visited 7921134
raw [8646402, 9488126, 8205125, 8212395, 8410005] / [7856337, 7779159, 7997751, 7921134, 8557007]
32 owners 12137865 visited 11706894
raw [12137865, 12984015, 12286660, 12097844, 12110162] / [11706894, 11813684, 11943071, 11517746, 11557868]
```

## Final matched rings raw timing (ns)

```text
rings 8: checksum some 140 historical root names 27 class-mask keys 7
C513: 1507390827 [1490980848, 1507390827, 1573604701, 1554084033, 1468875162]
final: 4851790 [5047484, 2747263, 4851790, 3255708, 6657758]
```

## Final matched chain raw timing (ns)

```text
chain 24: checksum some 244 historical root names 30 class-mask keys 30
C513: 3430233154 [3335064129, 3450233663, 3394080254, 3430233154, 3490237615]
final: 14936884 [14936884, 13407111, 17966196, 13707563, 18921955]
```

## Final matched reciprocal raw timing (ns)

```text
reciprocal 16: checksum some 108 historical root names 21 class-mask keys 5
C513: 91763874 [105950084, 91763874, 92327211, 91458324, 90570990]
final: 1808160 [2282383, 1804986, 1808160, 1628079, 1809923]
```

## Harness FastVisitedShapes

```lean
import Yulang.GeneralDeclarativeI65I74G07FastIndexedWorklistC415Packet514
open Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open Yulang.GeneralDeclarativeI65.I72.ResidualScope508.LegacyFixture511

def stageSample514 (run : Unit → Bool) : IO Nat := do
  let st ← IO.monoNanosNow
  if !run () then throw (IO.userError "unexpected result")
  let ed ← IO.monoNanosNow
  pure (ed-st)

def stageMedian514 (t : List Nat) := ((t.mergeSort (·≤·))[t.length/2]?).getD 0

def labelShapeOwner514 (n : Nat) : Nat := n

def expectedWidths514 (packet : Option CompactSparseC415Packet511) (n : Nat) : Bool :=
  ((packet.map fun w => (sparseC415Widths512 w).foldl (fun n p => n+p.1+p.2) 0).getD 0) == 76+8*n

def main (args : List String) : IO Unit := do
  let isPacket := args[0]? = some "packet"
  let sizes : List Nat := if isPacket then [0,4,8,16,24,32] else [32,64,128,256,512,1024,2048]
  for n in sizes do
    let s := typedNestedStructuralRows514 n
    let a := fun () => !rawSiteWithIndexedShapes514 s labelShapeOwner514
      (shapeOwnerAdjacency514 s labelShapeOwner514) n
    let b := fun () => !rawSiteWithFastVisited514 s labelShapeOwner514
      (shapeOwnerAdjacency514 s labelShapeOwner514) n
    let some p := authoredTwoRingsC415514 n | throw (IO.userError "typed packet source unavailable")
    let old := if isPacket then (fun () => expectedWidths514 (computeC415WithIndexedShapeOwners514 p) n) else a
    let new := if isPacket then (fun () => expectedWidths514 (computeFastIndexedVisitsC415Packet514 p) n) else b
    let mut prior := []
    let mut index := []
    for trial in List.range 5 do
      if trial % 2 = 0 then
        prior := (← stageSample514 old)::prior
        index := (← stageSample514 new)::index
      else
        index := (← stageSample514 new)::index
        prior := (← stageSample514 old)::prior
    IO.println s!"{n} owners {stageMedian514 prior} visited {stageMedian514 index}"
    IO.println s!"raw {repr prior.reverse} / {repr index.reverse}"
```

## Harness FinalMatchedC514

```lean
import Yulang.GeneralDeclarativeI65I74G07FastIndexedWorklistC415Packet514
open Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open Yulang.GeneralDeclarativeI65.I72.ResidualScope508.LegacyFixture511
open Yulang.GeneralDeclarativeI65.I72.OpenTail414 (boundNames496 boundGenerators496)

def orderCheck514 (c : CompactSparseC415Packet511) : Nat :=
  (sparseC415Widths512 c).foldl (fun n p => n+p.1+p.2) 0

def elapsed514 (p : Yulang.GeneralDeclarativeI65.I72.Checker408.Problem) (compute : Yulang.GeneralDeclarativeI65.I72.Checker408.Problem → Option CompactSparseC415Packet511) : IO (Nat × Nat) := do
  let st ← IO.monoNanosNow
  match (compute p).map orderCheck514 with
  | some trace =>
    let en ← IO.monoNanosNow
    pure (en-st,trace)
  | none => throw (IO.userError "expected same C415 packet")

def median514 (xs : List Nat) : Nat :=
  ((xs.mergeSort (· ≤ ·))[xs.length/2]?).getD 0

def selectFamily514 (tag : String) (n : Nat) : Option Yulang.GeneralDeclarativeI65.I72.Checker408.Problem :=
  if tag = "rings" then authoredTwoRingsC415514 n
  else if tag = "chain" then authoredLiteralChainC415514 n
  else connectedAuthoredC415513 n

def main (args : List String) : IO Unit := do
  let family := args[0]?.getD "rings"
  let mode := args[1]?.getD "matched"
  let rounds := (args[2]?.bind String.toNat?).getD 5
  let sizes : List Nat := if let some n := mode.toNat? then [n]
    else if mode = "wide" then [24,48,64,96,128]
    else if family = "rings" then [0,4,8]
    else if family = "chain" then [8,16,24]
    else [0,8,16,24]
  let modes := [("C513",computeSparseRawSeedC415Packet513),("final",computeFastIndexedVisitsC415Packet514)]
  for n in sizes do
    let some p := selectFamily514 family n | throw (IO.userError "could not build typed fixture")
    let mut observations : List (String × Nat) := []
    let mut checksum := none
    for j in List.range rounds do
      for (tag,compute) in (modes.drop (j%modes.length) ++ modes.take (j%modes.length)) do
        let (ns,val) ← elapsed514 p compute
        if checksum.getD val != val then throw (IO.userError "different packet checksum")
        observations := (tag,ns)::observations
        checksum := some val
    let s := p.state.core.current.ordinary
    let hist := originalNamesInHistoricalOrder512 s 0
    let t := fullSccMixedDirectedRows514 (trimmableGraphRelationships512 s)
    IO.println s!"{family} {n}: checksum {repr checksum} historical root names {hist.length} class-mask keys {(hist.map t.labels.lookup).eraseDups.length}"
    for (tag,_) in modes do
      let xs := (observations.reverse.filter fun p => p.1 = tag).map Prod.snd
      IO.println s!"{tag}: {median514 xs} {repr xs}"
```
