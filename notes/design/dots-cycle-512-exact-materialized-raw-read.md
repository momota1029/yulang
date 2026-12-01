# C512: materialize the original raw rule separately from the historical mixed rank rule

The small support-growth tests point to work in legacy discovery rather than construction of the newer rank pair tables. The raw rule is not the historical mixed SCC: it closes mutual ordinary bounds together with literal variable alias edges, after computing the ordinary directed closures separately. Store these exact existing pairs as data once and supply them to the original structural checks. Prove site and demand bits identical to the existing raw checks on all inputs, and test the genuine record separating raw and historical scope. This is an internal representation experiment; original raw precedence and default dispatch are unchanged.

Reuse one strict raw alias pair table in the legacy closed-source reader at the root, int field, residual where root, and str field. Compare the entire dependent verified source result for every old problem. Carry the alternative reader through the already materialized rank producer without changing external replay. In timing, keep the exact original raw graph separate from the mixed rank graph; a faster mixed bit would be the wrong rule for discovery.

## Measurements: separate raw pair data removes the dominant discovery cost in this fixture

Same authored family with a fixed highest slot and extra distinct inert self-identities. The old comparator is the **previous already materialized rank-only** producer, not the dense producer. Five alternating trials per bounded point use the same map, same final replay guard, and matching width checksums in both implementations. At 0, 2 and 4 extra names the old medians were about 7.55, 66.64 and 354.08 ms; both graphs as distinct materialized pair tables gave about 1.30, 2.15 and 3.56 ms respectively. The complete dependent discovery result and historical packet are proved equal on all inputs, so the speed is not from overriding the stricter historical test or relaxing the original raw rule. Own fold/closure shape caches remain independently scoped.

```text
extra_names new_rank_only_ns both_raw_and_rank_pairs_ns checksum
0 7550303 1299666 44
observations 0: [9443823, 7550303, 7084492, 7656834, 7137022] / [1415330, 1299666, 1291704, 1282280, 1300808]
widths 0: some [(5, 6), (5, 6), (5, 6), (5, 6)]
2 66641300 2153011 60
observations 2: [66435320, 66641300, 72343432, 66819173, 65201623] / [2484329, 2153011, 2149375, 2132139, 2444779]
widths 2: some [(7, 8), (7, 8), (7, 8), (7, 8)]
4 354083599 3557315 76
observations 4: [351243176, 355652964, 371550330, 351068449, 354083599] / [3567529, 3495100, 4143677, 3517274, 3557315]
widths 4: some [(9, 10), (9, 10), (9, 10), (9, 10)]
```

A separate **optimized-only** run used three trials at each wider point to locate remaining costs. There is no matched old timing at 8, 12, 16, 24 or 32 extra names. New execution still grows with actual support. Import, process startup, and printing are outside the clock; one Lean runtime thread, Lean 4.35.0 `lean --run`, both runs exit 0. No test on shipping Rust or full Yulang dispatch.

```text
extra_names optimized_only_ns checksum
8 9902929 108
observations 8: [11799919, 9564879, 9902929]
widths 8: some [(13, 14), (13, 14), (13, 14), (13, 14)]
12 22616455 140
observations 12: [23482731, 22616455, 22307780]
widths 12: some [(17, 18), (17, 18), (17, 18), (17, 18)]
16 48354336 172
observations 16: [48354336, 47983347, 48792036]
widths 16: some [(21, 22), (21, 22), (21, 22), (21, 22)]
24 161422935 236
observations 24: [161422935, 160970491, 162340957]
widths 24: some [(29, 30), (29, 30), (29, 30), (29, 30)]
32 449003150 300
observations 32: [452597501, 431329799, 449003150]
widths 32: some [(37, 38), (37, 38), (37, 38), (37, 38)]
```

Reproduce with the verified modules on the Lean search path and `LEAN_NUM_THREADS=1 lean --trust=0 -DwarningAsError=true -j 1 --run Dual.lean` (bounded comparator) or `DualWide.lean` (optimized only).

### Dual.lean

```lean
import Yulang.GeneralDeclarativeI65I74G07DualMaterializedC415512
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
    | none => [0,2,4]
  IO.println "extra_names new_rank_only_ns both_raw_and_rank_pairs_ns checksum"
  for n in pts do
    let mut stock : List Nat := []
    let mut trimmed : List Nat := []
    let mut digest := 0
    for j in List.range 5 do
      let ((a,c),(b,d)) ←
        if j % 2 = 0 then do
          let m ← trimSample512 materializedOnGrowingSupport512 n
          let t ← trimSample512 dualOnGrowingSupport512 n
          pure (m,t)
        else do
          let t ← trimSample512 dualOnGrowingSupport512 n
          let m ← trimSample512 materializedOnGrowingSupport512 n
          pure (m,t)
      if c ≠ d then throw (IO.userError "packet widths differ")
      stock := a::stock
      trimmed := b::trimmed
      digest := c
    IO.println s!"{n} {trimMed512 stock} {trimMed512 trimmed} {digest}"
    IO.println s!"observations {n}: {repr stock.reverse} / {repr trimmed.reverse}"
    IO.println s!"widths {n}: {repr (dualOnGrowingSupport512 n)}"
```

### DualWide.lean

```lean
import Yulang.GeneralDeclarativeI65I74G07DualMaterializedC415512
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

def main : IO Unit := do
  IO.println "extra_names optimized_only_ns checksum"
  for n in [8,12,16,24,32] do
    let mut times : List Nat := []
    let mut expected := 0
    for _ in List.range 3 do
      let (t,c) ← trimSample512 dualOnGrowingSupport512 n
      times := t::times
      expected := c
    IO.println s!"{n} {trimMed512 times} {expected}"
    IO.println s!"observations {n}: {repr times.reverse}"
    IO.println s!"widths {n}: {repr (dualOnGrowingSupport512 n)}"
```
