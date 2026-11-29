# C514: the exact proven prepared packet with direct worklists

The new alternative producer can omit the repeated final dynamic replay call only if its unguarded prepared packet is proved equal to the independent C512 prepared producer **before** the guard. Apply the already proved C512 receipt replay theorem to each successful emission; then the same dependent verified object and same full Option/wire/rejection follow. This is a separate experimental candidate, not removal of the existing guard, a change of acceptance/priority, or a default change. Benchmark the old C513, gated C514, and fused C514 paths in the same exact authored controls, including forged outcomes. Compare only successes that actually execute packet generation; test general rejection separately in the kernel.

The guarded direct structural path and the independently proved fused path have the same complete Option result. The latter recovers the exact dependent original selection when separately replayed; kernel checks exercise the authored asymmetric two-ring source, an actual raw shape cycle, and a duplicate split. It does not remove the existing checker or guard.

One-thread Lean 4.35.0 runs, five rotated samples per matched setting. Labels C513 = previous exact literal-opposites candidate, scc = C514 full SCC and cached returns, shape = only the necessary shape rows with final replay, fused = same exact preparation without the repeated replay call. For two 11-name rings, old 1.49 s, SCC 137 ms, shape 98 ms, fused 95 ms. In this fixture the final replay call alone is not the principal cost. On the reciprocal 16-edge case, the move from SCC to structural worklists reduced roughly 90 ms to roughly 37 ms; the candidate is not a Rust/default performance result.

## rings matched raw log (ns)

```text
rings 0: checksum some 76
C513: 28831605 [30012211, 28831605, 30109928, 28520637, 27751831]
scc: 13489719 [14079016, 13489719, 16790766, 12868874, 13364641]
shape: 10437355 [10726090, 10474522, 10180289, 10437355, 10182342]
fused: 10349724 [10363915, 10655554, 10303774, 10109643, 10349724]
rings 4: checksum some 108
C513: 305969095 [305969095, 299976082, 313671620, 300587562, 310219546]
scc: 53636891 [53636891, 53106442, 52823957, 53823331, 61976229]
shape: 38482788 [38597580, 38482788, 37952619, 38469096, 38987627]
fused: 39007667 [39170122, 38419962, 40979995, 37953150, 39007667]
rings 8: checksum some 140
C513: 1494633173 [1520284959, 1494633173, 1526664675, 1489771296, 1481640268]
scc: 137093099 [136715965, 135841529, 137093099, 173022461, 138335871]
shape: 97893988 [98433910, 93687697, 101197436, 97893988, 97815254]
fused: 95483395 [91853457, 91769708, 95845056, 97032641, 95483395]
```

## chain matched raw log (ns)

```text
chain 4: checksum some 84
C513: 18519148 [19804973, 18461331, 18461030, 18519148, 19698423]
scc: 13221285 [13221285, 12804749, 12804809, 13810002, 13653226]
shape: 10642566 [10642566, 10526480, 10468994, 10743076, 11099513]
fused: 10549405 [10345248, 10241201, 12464297, 10549405, 10683988]
chain 8: checksum some 116
C513: 84702532 [82314858, 84702532, 86532706, 80268589, 100976531]
scc: 36408929 [70916317, 37979402, 35453490, 35321308, 36408929]
shape: 30218534 [35914364, 34512114, 29556006, 30218534, 30069560]
fused: 30387618 [35706031, 36543372, 30387618, 29057527, 30152996]
chain 16: checksum some 180
C513: 752594403 [795618940, 776426633, 748106160, 734174566, 752594403]
scc: 164204581 [165211645, 164204581, 177635729, 161425792, 160865969]
shape: 135095540 [140371373, 146114243, 130717652, 134533844, 135095540]
fused: 139012368 [174599789, 139012368, 129742034, 141430864, 134732073]
chain 24: checksum some 244
C513: 3509933246 [3509933246, 3515571113, 3562844239, 3313256136, 3406316170]
scc: 446723240 [454919887, 445026731, 446723240, 443781785, 478683435]
shape: 402913967 [392838656, 420310541, 422637983, 381754011, 402913967]
fused: 391988667 [389250467, 399604023, 400352292, 389856103, 391988667]
```

## reciprocal matched raw log (ns)

```text
reciprocal 0: checksum some 44
C513: 1959148 [3356811, 1959148, 2203917, 1621259, 1894511]
scc: 1773759 [2063174, 1672878, 1773759, 1986139, 1757435]
shape: 1514750 [1757545, 1393147, 1514750, 1425475, 1596002]
fused: 1379326 [1319866, 1535210, 1554499, 1379326, 1342600]
reciprocal 4: checksum some 60
C513: 7465174 [6986052, 8248241, 7465174, 7584422, 7002287]
scc: 7728410 [7728410, 7798925, 7213034, 7538905, 9960618]
shape: 5552285 [5552285, 5309410, 5603272, 5765365, 5159444]
fused: 5108166 [5018501, 5057149, 5389439, 5251062, 5108166]
reciprocal 8: checksum some 76
C513: 20626387 [20694500, 20199604, 20626387, 20472846, 20714059]
scc: 20884125 [21121462, 20884125, 21159510, 20751746, 20501579]
shape: 11944483 [11944483, 12168501, 11635258, 12852199, 11786756]
fused: 11720256 [12111945, 11720256, 12008460, 11583259, 11656179]
reciprocal 16: checksum some 108
C513: 88956515 [88956515, 87243309, 89360324, 103651092, 87093223]
scc: 89161915 [90236532, 89161915, 88481171, 89966986, 87779836]
shape: 37589590 [38632842, 35869362, 38288942, 37589590, 36627692]
fused: 35955130 [35306881, 35955130, 36536105, 35324702, 36400491]
reciprocal 24: checksum some 140
C513: 255118189 [254270142, 255118189, 275393411, 256771386, 253839810]
scc: 257750649 [255228365, 257750649, 265290081, 255306652, 260770570]
shape: 81512026 [81384114, 81512026, 85703382, 82908146, 80431646]
fused: 81444495 [84126639, 83974722, 81444495, 79620762, 80819538]
```

## Harness

```lean
import Yulang.GeneralDeclarativeI65I74G07FusedStructuralC415Packet514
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
    else if mode = "wide" then [16,24,32,48,64,96]
    else if family = "rings" then [0,4,8]
    else if family = "chain" then [4,8,16,24]
    else [0,4,8,16,24]
  let modes := if mode = "wide" then [("fused",computeFusedStructuralC415Packet514)]
    else [("C513",computeSparseRawSeedC415Packet513),("scc",computeFullSccC415Packet514),
      ("shape",computeDirectStructuralC415Packet514),("fused",computeFusedStructuralC415Packet514)]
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
    IO.println s!"{family} {n}: checksum {repr checksum}"
    for (tag,_) in modes do
      let xs := (observations.reverse.filter fun p => p.1 = tag).map Prod.snd
      IO.println s!"{tag}: {median514 xs} {repr xs}"
```
