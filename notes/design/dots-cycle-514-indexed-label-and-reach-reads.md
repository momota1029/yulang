# C514: indexed exact reads for repeated ranking probes

Index the actual name-to-class rows and the directed quotient's actual reached rows once with trees. Prove first-match compatibility with the ordered source association lists even if keys repeat, preserve inactive-name fallback, and equate indexed reached-target membership to the uncompacted read. Only the local lookup changes; the historical name order, raw/mixed distinction, strict diagonals, shapes, palette choices, packet guard and dependent replay theorem are unaffected. Measure the whole pipeline rather than extrapolating the cost of one lookup.

## Measurements

Sampled every exact alternative with the same typed source and checksum, process import excluded, Lean 4.35.0 single-thread, five rotated trials per matched point. Fused = previous direct shape worklists without repeated guard; memo = rank once per actual class; indexed = same scores/semantics using trees for label and reached-target lookup. Rings 8 has 27 historical root names and 7 mask keys, at about 96.0 / 7.0 / 4.1 ms. Rings 32 has 75 names and 7 keys, at about 1.65 s / 38.8 ms / 15.3 ms. All-size packets remain exactly equal by theory, not merely checksums. All wide results below are indexed-only; no matched speed ratio is claimed at those sizes.

## rings-matched raw timing (ns)

```text
rings 4: checksum some 108 historical root names 19 class-mask keys 7
fused: 38173882 [41358622, 38143786, 38837269, 37532617, 38173882]
memo: 4240739 [4240739, 3999536, 4254229, 4361992, 4144584]
indexed: 2647983 [2647983, 2457276, 2833182, 2842395, 2520201]
rings 8: checksum some 140 historical root names 27 class-mask keys 7
fused: 96039784 [94868933, 112787206, 143596809, 95612001, 96039784]
memo: 6971186 [7222604, 6746888, 7701825, 6971186, 6708161]
indexed: 4082080 [4082080, 3995050, 7837800, 3660206, 4163483]
rings 16: checksum some 204 historical root names 43 class-mask keys 7
fused: 336861479 [373512266, 367184752, 327786619, 327575762, 336861479]
memo: 14729095 [14518268, 14025056, 14903447, 14729095, 16958238]
indexed: 6754349 [6568561, 6754349, 6924916, 6728171, 6962754]
rings 24: checksum some 268 historical root names 59 class-mask keys 7
fused: 789707958 [788094765, 788414957, 857574374, 798504227, 789707958]
memo: 25051793 [25051793, 24658756, 25363635, 25349424, 24582211]
indexed: 10366686 [10331850, 10268357, 10557294, 10366686, 10405664]
rings 32: checksum some 332 historical root names 75 class-mask keys 7
fused: 1653538466 [1653538466, 1579123391, 1691709863, 1701881591, 1546606714]
memo: 38773391 [39439941, 38773391, 45363196, 38593362, 36602472]
indexed: 15280204 [21250750, 14676778, 17386087, 15280204, 14482737]
```

## chain-matched raw timing (ns)

```text
chain 8: checksum some 116 historical root names 14 class-mask keys 14
fused: 30798977 [48100085, 49182491, 29617082, 30195541, 30798977]
memo: 5221351 [9075879, 8466523, 5212147, 5221351, 5012978]
indexed: 4595981 [5560049, 5255220, 4595981, 3110270, 3083019]
chain 16: checksum some 180 historical root names 22 class-mask keys 22
fused: 133906681 [171402679, 131445645, 133906681, 134073612, 130206554]
memo: 15416469 [15532123, 15416469, 14971821, 15424121, 15337409]
indexed: 8010689 [7857599, 7921294, 8322817, 8132226, 8010689]
chain 24: checksum some 244 historical root names 30 class-mask keys 30
fused: 386771496 [386771496, 384841007, 405122281, 387558577, 385654348]
memo: 36241574 [33402497, 34241145, 41154486, 39259758, 36241574]
indexed: 16256961 [15824231, 15596500, 16256961, 17571012, 16495678]
chain 32: checksum some 308 historical root names 38 class-mask keys 38
fused: 930859363 [930859363, 903882133, 937780878, 893603047, 959968243]
memo: 63995056 [63995056, 62893212, 69784151, 65584507, 63122588]
indexed: 28836188 [27579269, 29118684, 27443413, 30521582, 28836188]
```

## reciprocal-matched raw timing (ns)

```text
reciprocal 0: checksum some 44 historical root names 5 class-mask keys 5
fused: 1539902 [2978202, 1415265, 1334114, 1570969, 1539902]
memo: 787503 [822516, 836797, 751749, 787503, 639911]
indexed: 755475 [755475, 763617, 736866, 657367, 775935]
reciprocal 8: checksum some 76 historical root names 13 class-mask keys 5
fused: 11489532 [12142703, 11564555, 11489532, 11303703, 11325866]
memo: 2358271 [2393223, 2239092, 2458571, 2270659, 2358271]
indexed: 1686072 [1838961, 1756167, 1686072, 1655306, 1682486]
reciprocal 16: checksum some 108 historical root names 21 class-mask keys 5
fused: 36780958 [36151673, 36042439, 37311315, 36780958, 36816351]
memo: 4488460 [4488460, 4320718, 4545726, 4891044, 4376601]
indexed: 3079414 [2822067, 3228107, 3169329, 3079414, 2881327]
reciprocal 24: checksum some 140 historical root names 29 class-mask keys 5
fused: 90349738 [155024059, 109106444, 84104265, 90349738, 86012171]
memo: 7660523 [13678429, 7322135, 8393826, 7660523, 7425896]
indexed: 4921790 [4921790, 4506136, 5140796, 4378489, 8896169]
reciprocal 32: checksum some 172 historical root names 37 class-mask keys 5
fused: 156103655 [165459070, 154295238, 154511647, 156103655, 156770627]
memo: 11092242 [11201598, 10727899, 11049016, 11092242, 15729162]
indexed: 6342941 [6227555, 6342941, 6575955, 6429353, 6321799]
```

## rings-wide raw timing (ns)

```text
rings 32: checksum some 332 historical root names 75 class-mask keys 7
indexed: 14846032 [16674108, 14846032, 14545566]
rings 48: checksum some 460 historical root names 107 class-mask keys 7
indexed: 27564203 [27564203, 25411705, 27704065]
rings 64: checksum some 588 historical root names 139 class-mask keys 7
indexed: 39646989 [39646989, 38809868, 41857505]
rings 96: checksum some 844 historical root names 203 class-mask keys 7
indexed: 75861837 [77155902, 75861837, 75103796]
rings 128: checksum some 1100 historical root names 267 class-mask keys 7
indexed: 124445205 [124445205, 124030165, 129815529]
```

## chain-wide raw timing (ns)

```text
chain 32: checksum some 308 historical root names 38 class-mask keys 38
indexed: 30376393 [30376393, 32057715, 28311097]
chain 48: checksum some 436 historical root names 54 class-mask keys 54
indexed: 66524169 [66267639, 67403514, 66524169]
chain 64: checksum some 564 historical root names 70 class-mask keys 70
indexed: 130629024 [130629024, 124518076, 149914327]
chain 96: checksum some 820 historical root names 102 class-mask keys 102
indexed: 336499513 [347919394, 336499513, 335693174]
chain 128: checksum some 1076 historical root names 134 class-mask keys 134
indexed: 701119648 [701119648, 721083930, 684829758]
```

## Harness

```lean
import Yulang.GeneralDeclarativeI65I74G07IndexedRankC415Packet514
import Yulang.GeneralDeclarativeI65I74G07TypedDirectedFamilies514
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
    else if mode = "wide" then [32,48,64,96,128]
    else if family = "rings" then [4,8,16,24,32]
    else if family = "chain" then [8,16,24,32]
    else [0,8,16,24,32]
  let modes := if mode = "wide" then [("indexed",computeIndexedC415Packet514)]
    else [("fused",computeFusedStructuralC415Packet514),("memo",computeClassMemoC415Packet514),
      ("indexed",computeIndexedC415Packet514)]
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
