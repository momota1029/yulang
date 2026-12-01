# C514: compute the required predecessor mask without retaining all directed reach rows

The four historical shape/colour sites need only exact strong-component equality and nonempty structural paths; neither needs the rest of the directed reach relation. Build exact SCC labels and the reverse quotient's literal adjacency once. For a specific class mask, visit backwards from that class, then construct the original predecessor mask in precisely its old actual-name order, adding the old identity bit. Only one reached set is needed per scored mask. Reuse one exact mask per class on each historical name list. For shape/colour the callback is label equality, proved to coincide with old mixed mutual-reach aliasing (raw decisions remain independent). Preserve the guarded whole Option and the dependent original replay. Report separate graph storage, output masks, future host allocation tests, and original proof scope.

## Validation and costs

The reference prep-before-guard, dependent where entry, rejection and complete Option wire are preserved for every problem. The actual rings and plain one-way chain replay to residual 3, occurrence [61,0], parent ordinal 0 and child ordinal 1. The new candidate leaves the default and the C513/C514 guarded implementations unchanged.

Same-process, same input, one-thread Lean 4.35.0. Five rotated trials at each matched point. At two 11-name rings (rings 8), exact earlier C513 producer 1.476 s, indexed C514 4.22 ms, on-demand C514 3.56 ms. At chain 24 (25 one-way intervals) the corresponding medians are 3.386 s, 17.06 ms, and 16.89 ms. In the separate wider matched comparison of the two new paths, one-way chain 128 is approx. 713 ms indexed versus 899 ms on demand. Avoiding the retained global strict reach rows is not a uniform speedup. The same selected payload is proved for all inputs; checksum equality is only a runtime sanity check. Wide tables do not give a C513 ratio. Neither code allocation bytes nor process RSS, Rust runtime, default dispatch or the whole Lean tree were measured.

## rings-matched raw timing (ns)

```text
rings 0: checksum some 76 historical root names 11 class-mask keys 7
C513: 29019582 [32460014, 29160864, 27798225, 28880533, 29019582]
indexed: 1601307 [2308891, 1601307, 1594448, 1607837, 1491622]
on-demand: 1487236 [1697623, 1639184, 1487236, 1418563, 1373786]
rings 4: checksum some 108 historical root names 19 class-mask keys 7
C513: 303728417 [303431528, 309150979, 311745618, 303728417, 299934609]
indexed: 2696631 [2811548, 2488392, 2721920, 2696631, 2470041]
on-demand: 2264975 [2264975, 2244165, 2476221, 2293297, 2256059]
rings 8: checksum some 140 historical root names 27 class-mask keys 7
C513: 1476007860 [1465620927, 1454800532, 1476007860, 1510143095, 1496869649]
indexed: 4215067 [4522910, 3790988, 4215067, 4304722, 3778699]
on-demand: 3562865 [3628222, 3257625, 4308347, 3562865, 3241941]
```

## chain-matched raw timing (ns)

```text
chain 8: checksum some 116 historical root names 14 class-mask keys 14
C513: 84218840 [84218840, 84470030, 81416978, 83811562, 93436084]
indexed: 3295729 [4334402, 3390983, 3295729, 3259766, 3037529]
on-demand: 3256560 [3514771, 3121716, 4538792, 2921854, 3256560]
chain 16: checksum some 180 historical root names 22 class-mask keys 22
C513: 715476671 [722065728, 715476671, 696704669, 697998509, 828720297]
indexed: 8007373 [8343502, 8416943, 8007373, 7768853, 7593817]
on-demand: 7802453 [8013903, 7771717, 7802453, 7967032, 7605656]
chain 24: checksum some 244 historical root names 30 class-mask keys 30
C513: 3385672720 [3733090041, 3358156757, 3343760100, 3385672720, 3397175850]
indexed: 17058058 [17058058, 16168246, 19747724, 17822822, 16120503]
on-demand: 16886240 [17190017, 16436802, 18020618, 16708052, 16886240]
```

## reciprocal-matched raw timing (ns)

```text
reciprocal 0: checksum some 44 historical root names 5 class-mask keys 5
C513: 1617330 [3136894, 1670419, 1617330, 1591391, 1592263]
indexed: 631725 [988920, 626998, 655441, 631725, 623613]
on-demand: 608070 [764995, 608070, 608050, 584846, 610834]
reciprocal 8: checksum some 76 historical root names 13 class-mask keys 5
C513: 18830367 [20169692, 18830367, 18758852, 18761815, 19194703]
indexed: 1616098 [1793754, 1616098, 1684450, 1611331, 1588918]
on-demand: 1454496 [1454496, 1455197, 1543580, 1448497, 1433095]
reciprocal 16: checksum some 108 historical root names 21 class-mask keys 5
C513: 83774560 [83774560, 84298283, 83615872, 83430113, 83858355]
indexed: 2998276 [3040410, 2875573, 3205957, 2998276, 2786119]
on-demand: 2646440 [2646440, 2822103, 2720271, 2538870, 2506541]
reciprocal 24: checksum some 140 historical root names 29 class-mask keys 5
C513: 248020044 [249880298, 243987260, 247729369, 248020044, 251490278]
indexed: 4618220 [5666780, 4362818, 4632472, 4618220, 4310780]
on-demand: 3895609 [3900987, 3819155, 4009921, 3895609, 3786156]
```

## rings-wide raw timing (ns)

```text
rings 24: checksum some 268 historical root names 59 class-mask keys 7
indexed: 10893544 [12382658, 10815218, 10893544]
on-demand: 9096769 [9480567, 9096769, 9011881]
rings 48: checksum some 460 historical root names 107 class-mask keys 7
indexed: 25898661 [25898661, 27211168, 25053288]
on-demand: 22858634 [22858634, 22894326, 22546203]
rings 64: checksum some 588 historical root names 139 class-mask keys 7
indexed: 41450416 [41450416, 39573034, 41520086]
on-demand: 38494800 [38494800, 46953539, 35425759]
rings 96: checksum some 844 historical root names 203 class-mask keys 7
indexed: 76238049 [81067933, 74553021, 76238049]
on-demand: 68968802 [70192905, 68968802, 67331286]
rings 128: checksum some 1100 historical root names 267 class-mask keys 7
indexed: 125843331 [125843331, 125965625, 123936920]
on-demand: 111420631 [111420631, 113148794, 111287110]
```

## chain-wide raw timing (ns)

```text
chain 24: checksum some 244 historical root names 30 class-mask keys 30
indexed: 15427002 [17450039, 15393922, 15427002]
on-demand: 16777856 [16857666, 16777856, 16331735]
chain 48: checksum some 436 historical root names 54 class-mask keys 54
indexed: 69435923 [66476111, 69435923, 72401590]
on-demand: 76371652 [76371652, 72811374, 80042137]
chain 64: checksum some 564 historical root names 70 class-mask keys 70
indexed: 126586866 [132954340, 126586866, 125758040]
on-demand: 147355864 [151611076, 147355864, 142315182]
chain 96: checksum some 820 historical root names 102 class-mask keys 102
indexed: 332309717 [342519574, 328463309, 332309717]
on-demand: 402458653 [402638749, 402458653, 391674042]
chain 128: checksum some 1076 historical root names 134 class-mask keys 134
indexed: 713394518 [702033666, 746589917, 713394518]
on-demand: 899181967 [942043518, 899181967, 889396278]
```

## Harness

```lean
import Yulang.GeneralDeclarativeI65I74G07OnDemandC415Packet514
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
  let modes := if mode = "wide" then [("indexed",computeIndexedC415Packet514),("on-demand",computeC415OnDemandDirected514)]
    else [("C513",computeSparseRawSeedC415Packet513),("indexed",computeIndexedC415Packet514),
      ("on-demand",computeC415OnDemandDirected514)]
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
