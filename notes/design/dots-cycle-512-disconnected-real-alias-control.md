# C512: a bounded non-reflexive alias control

The main timing family grew the set of names with written reflexive aliases. As a distinct control append an actual variable-equality chain outside the original record and keep one high padding name fixed. The already supplied ordinary model extends by bottom on those disconnected names, while the alias edges are not discarded by the reflexive-graph filter. Test a few concrete supports and the same historical typed C415 replay. This is not a model of arbitrary connected authored programs. Treat any timing range as a narrow control, not an asymptotic guarantee.

The guarded previous rank-only implementation versus the guarded dual-materialized implementation, five alternating trials each, includes the same authenticated original Problem and width checksum. For 0/2/4 actual non-reflexive equations, the old medians were about 7.39/155.65/839.06 ms, the new medians about 1.37/5.28/14.88 ms. Both preserve the complete packet by the earlier arbitrary-input theorem. This disconnected-chain family rules out a trivial explanation solely from deleting self equalities, not from the fixed original authored record/candidate or from corpus-scale assumptions. Exit 0; Lean 4.35.0, one runtime thread, `lean --run`, process start/imports excluded.

```text
chain_rows old_rank_only_ns both_raw_and_rank_pairs_ns checksum
0 7392694 1366927 44
observations 0: [9748249, 7780556, 7392694, 7309048, 7282598] / [1422700, 1311163, 1307317, 1366927, 1443572]
widths 0: some [(5, 6), (5, 6), (5, 6), (5, 6)]
2 155654803 5279444 60
observations 2: [155955765, 155654803, 153469994, 156773826, 155357265] / [5639836, 5128697, 5279444, 5097761, 5459845]
widths 2: some [(8, 7), (8, 7), (8, 7), (8, 7)]
4 839056301 14879197 68
observations 4: [839056301, 834505673, 832820336, 886456788, 841473582] / [15509958, 14352105, 14925909, 14331455, 14879197]
widths 4: some [(10, 7), (10, 7), (10, 7), (10, 7)]
```

With all verified imports, reproduce using `LEAN_NUM_THREADS=1 lean --trust=0 -DwarningAsError=true -j 1 --run Chain.lean`.

```lean
import Yulang.GeneralDeclarativeI65I74G07DisconnectedAliasChainControl512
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
  IO.println "chain_rows old_rank_only_ns both_raw_and_rank_pairs_ns checksum"
  for n in pts do
    let mut stock : List Nat := []
    let mut trimmed : List Nat := []
    let mut digest := 0
    for j in List.range 5 do
      let ((a,c),(b,d)) ←
        if j % 2 = 0 then do
          let m ← trimSample512 rankOnlyOnRealAliasChain512 n
          let t ← trimSample512 dualOnRealAliasChain512 n
          pure (m,t)
        else do
          let t ← trimSample512 dualOnRealAliasChain512 n
          let m ← trimSample512 rankOnlyOnRealAliasChain512 n
          pure (m,t)
      if c ≠ d then throw (IO.userError "packet widths differ")
      stock := a::stock
      trimmed := b::trimmed
      digest := c
    IO.println s!"{n} {trimMed512 stock} {trimMed512 trimmed} {digest}"
    IO.println s!"observations {n}: {repr stock.reverse} / {repr trimmed.reverse}"
    IO.println s!"widths {n}: {repr (dualOnRealAliasChain512 n)}"
```
