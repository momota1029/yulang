# C514: make the structural traversal itself nontrivial

The directed C415 families grow actual ordinary bound edges but keep the selected record small. Test the raw worklist independently on an arbitrarily deep genuinely typed nested record, with one written child edge at every level and no aliases. It should visit every smaller level but never return to the starting level. Separately make the known regular-record fixture genuinely raw cyclic by adding correct mutual original binds, and verify an ordinary model still exists. These are focused raw-check controls, not larger accepted native C415 programs, and do not enable a new language rule.

The old raw structural closure and one-source raw worklist are timed with the same exact identity alias read; the kernel proves this is the old alias relation for this typed family. Both report no cycle. Five matched rotating Lean samples (one thread); at depth 32 median 1.5215 s for the old materialized structural checker and 1.925 ms for the worklist. Wide timings are worklist-only. These are raw-site Bool probes, distinct from complete packets or Rust runtime.

## matched raw timing (ns)

```text
depth 4, old 395985, single worklist 61122
raw ns [1285153, 374864, 602367, 395985, 356726] / [402045, 61122, 62164, 55644, 59900]
depth 8, old 4022772, single worklist 157868
raw ns [4336184, 3962791, 3885886, 4226097, 4022772] / [315395, 145679, 163396, 144668, 157868]
depth 16, old 66828231, single worklist 548726
raw ns [71832186, 70153823, 66828231, 65204272, 62914413] / [666203, 750389, 548726, 449907, 530017]
depth 24, old 390208464, single worklist 1011311
raw ns [392654324, 383399100, 390208464, 385914865, 502441790] / [1071983, 920775, 1572636, 913785, 1011311]
depth 32, old 1521514047, single worklist 1924946
raw ns [1505494911, 1521514047, 1557675921, 1536218044, 1487217523] / [1924946, 2368153, 1836312, 1544143, 2787625]
```

## wide raw timing (ns)

```text
depth 32, old 0, single worklist 1835301
raw ns [] / [2893373, 1835301, 1542701, 1836713, 1717103]
depth 64, old 0, single worklist 7531022
raw ns [] / [7062245, 7817001, 7531022, 7781057, 6765529]
depth 128, old 0, single worklist 24684668
raw ns [] / [28548823, 24684668, 24092698, 23898416, 27387545]
depth 256, old 0, single worklist 90330684
raw ns [] / [98545232, 89257549, 90330684, 88314251, 90638086]
depth 512, old 0, single worklist 364176894
raw ns [] / [356571967, 358545126, 366757411, 364176894, 400117475]
```

## Harness

```lean
import Yulang.GeneralDeclarativeI65I74G07TypedDeepStructuralControl514
open Yulang.GeneralDeclarativeI65.I72.ResidualScope508

def shapeBenchAlias514 (a b : Nat) : Bool := a == b

def shapeBenchOld514 (s : Raw511) (n : Nat) : Bool := originalSiteWithAliasGraph513 s shapeBenchAlias514 n
def shapeBenchNew514 (s : Raw511) (n : Nat) : Bool := originalRawStructuralWorklistBit514 s shapeBenchAlias514 n

def shapeSample514 (s : Raw511) (n : Nat) (new : Bool) : IO Nat := do
  let a ← IO.monoNanosNow
  let has := if new then shapeBenchNew514 s n else shapeBenchOld514 s n
  if has then throw (IO.userError "expected acyclic typed structure")
  let b ← IO.monoNanosNow
  pure (b-a)

def shapeMedian514 (xs : List Nat) : Nat := ((xs.mergeSort (· ≤ ·))[xs.length/2]?).getD 0

def main (args : List String) : IO Unit := do
  let wide := args[0]? = some "wide"
  let sizes : List Nat := if wide then [32,64,128,256,512] else [4,8,16,24,32]
  for n in sizes do
    let s := typedNestedStructuralRows514 n
    let mut old := []
    let mut work := []
    for j in List.range 5 do
      if wide then
        work := (← shapeSample514 s n true)::work
      else if j%2=0 then
        old := (← shapeSample514 s n false)::old
        work := (← shapeSample514 s n true)::work
      else
        work := (← shapeSample514 s n true)::work
        old := (← shapeSample514 s n false)::old
    IO.println s!"depth {n}, old {shapeMedian514 old}, single worklist {shapeMedian514 work}"
    IO.println s!"raw ns {repr old.reverse} / {repr work.reverse}"
```
