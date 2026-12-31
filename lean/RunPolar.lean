import Yulang.StructuralFocusSkew
import Yulang.DemandPolarTight

/-!
Compare the adaptive checker, the focused traversal and the batch
decision with the signed reference on a deterministic finite corpus.
The fallback count is for the separate focused traversal.
-/

open Yulang SignedStructural StructuralDecisions
open Demand.Interface.Dag (Polar)

private abbrev T := Ty 2 Nat
private abbrev R := Directed.Row 2 Nat
private def int : T := .base .int
private def str : T := .base .str

private def polar (pos : Bool) : T → Bool
  | .union x y => pos && polar pos x && polar pos y
  | .inter x y => !pos && polar pos x && polar pos y
  | .pair x y | .record _ x y => polar pos x && polar pos y
  | .variant _ x => polar pos x
  | .arrow x _ y _ => polar (!pos) x && polar pos y
  | _ => true

private theorem polar_iff (pos : Bool) (t : T) : polar pos t = true ↔ Polar pos t := by
  induction t generalizing pos <;>
    simp_all only [polar, Polar, Bool.and_eq_true, Bool.not_eq_true', and_assoc, eq_self, iff_self]

private def rows : List R :=
  let raw : R := [Directed.raw 0]
  let up := raw.map (Directed.protect 0 Directed.allowNone)
  let down := raw.map (Directed.release 0 Directed.allowNone)
  let other := down.map (Directed.protect 1 Directed.allowNone)
  [[], raw, up, down, other, up ++ down ++ raw, raw ++ raw]

private def corpus : List T :=
  let base : List T := [.bottom, .top, int, str, .base .bool, .emptyRecord]
  let binary := base.flatMap fun x => base.flatMap fun y =>
    [Ty.pair x y, .union x y, .inter x y]
  let records := base.flatMap fun x =>
    [Ty.record 0 x .emptyRecord, .record 1 x .emptyRecord,
     .record 0 x (.record 1 str .emptyRecord), .record 1 str (.record 0 x .emptyRecord),
     .record 0 x (.record 0 int .emptyRecord), .record 0 x int]
  let arrows := rows.flatMap fun r => rows.map fun s => Ty.arrow int r str s
  let nested := base.flatMap fun x =>
    [Ty.variant 0 x, .variant 1 x,
     .pair (.union int x) (.variant 0 x), .pair (.inter str x) (.variant 0 .top),
     .union (.inter x int) str, .inter (.union x int) str,
     .union (.variant 0 x) (.variant 1 x), .inter (.variant 1 x) (.variant 0 x),
     .arrow (.inter int x) [] (.union str x) [],
     .arrow (.union int x) [] (.inter str x) [],
     .arrow (.arrow (.union int x) [] str []) [] x [],
     .arrow (.arrow (.inter int x) [] str []) [] x []]
  (base ++ binary ++ records ++ arrows ++ nested).eraseDups

private structure Entry where
  type : T
  positive : Bool
  negative : Bool
  size : Nat

private def differential : IO Unit := do
  let pool := (corpus.map fun t => Entry.mk t (polar true t) (polar false t) (nodes t)).zipIdx
  let mut total := 0
  let mut accepted := 0
  let mut batchYes := 0
  let mut batchNo := 0
  let mut polarPairs := 0
  let mut polarYes := 0
  let mut fallbackYes := 0
  let mut fallbackNo := 0
  for (a, i) in pool do
    for (b, j) in pool do
      let expected := check signedRowCheck a.type b.type
      let plain := checkSigned a.type b.type
      let count := Focus.scan Focus.counted a.type b.type
      unless plain == expected && count.answer == expected do
        throw (IO.userError s!"pair=({i},{j}) reference={expected} plain={plain} counted={count.answer}")
      match Batch.tryCheck a.type b.type with
      | some ans =>
        unless expected == ans do throw (IO.userError s!"batch mismatch ({i},{j})")
        if ans then batchYes := batchYes + 1 else batchNo := batchNo + 1
      | none => pure ()
      total := total + 1
      if expected then accepted := accepted + 1
      if a.positive && b.negative then
        polarPairs := polarPairs + 1
        if expected then polarYes := polarYes + 1
        let bound := a.size * b.size
        unless count.calls ≤ bound && count.searches == 0 do
          throw (IO.userError s!"polar=({i},{j}) calls={count.calls} bound={bound} searches={count.searches}")
      if count.searches > 0 then
        if expected then fallbackYes := fallbackYes + 1 else fallbackNo := fallbackNo + 1
  unless polarYes > 0 && polarPairs > polarYes && fallbackYes > 0 && fallbackNo > 0 do
    throw (IO.userError "missing polar or fallback acceptance or rejection")
  IO.println s!"types={pool.length} pairs={total} accepted={accepted} rejected={total-accepted}"
  IO.println s!"polar={polarPairs} accepted={polarYes} rejected={polarPairs-polarYes}"
  IO.println s!"batch accepted={batchYes} rejected={batchNo} skipped={total-batchYes-batchNo}"
  IO.println s!"focused_fallback={fallbackYes+fallbackNo} accepted={fallbackYes} rejected={fallbackNo}"

private def skew : IO Unit := do
  for n in [0, 1, 2, 4, 6, 8, 16, 64, 256, 1024] do
    let a := Focus.Skew.source n
    let b := Focus.Skew.target n
    let c := Focus.scan Focus.counted a b
    unless !c.answer && !checkSigned a b && c.calls == n+n+1 && c.searches == 0 do
      throw (IO.userError s!"skew={n} calls={c.calls} searches={c.searches}")
    if n ≤ 8 then
      if check signedRowCheck a b then throw (IO.userError s!"reference accepted at {n}")
      IO.println s!"depth={n} calls={c.calls} reference_model={Focus.Skew.branches n n}"
    else
      IO.println s!"depth={n} calls={c.calls}"

private def balanced (make : Nat → T) (combine : T → T → T) (offset : Nat) : Nat → T
  | 0 => make offset
  | n + 1 =>
    combine (balanced make combine offset n) (balanced make combine (offset + 2^n) n)

private def repeated : Nat → T
  | 0 => int
  | n+1 =>
    let half := repeated n
    .union half half

private def scale : IO Unit := do
  for depth in [2, 4, 6, 8, 10] do
    let width := 2^depth
    let a := balanced Focus.Tight.offer Ty.union 0 depth
    let b := balanced Focus.Tight.demand Ty.inter 0 depth
    let route := Batch.choose a b 15
    let visits := Batch.fullVisits ⟨[a],[b]⟩
    let allowed := Batch.allowances a b 15
    unless route == .batch && Batch.tryCheck a b == some true && checkSigned a b &&
        visits == 8*width-2 && allowed ≤ 4*(nodes a + nodes b) do
      throw (IO.userError s!"balanced width={width} visits={visits}")
    let nested : T := .pair a (.variant 0 int)
    unless checkSigned nested (.pair b (.variant 0 .top)) &&
        !checkSigned nested (.pair b (.variant 0 str)) do
      throw (IO.userError s!"nested width={width}")
    if depth ≤ 6 then
      let c := Focus.scan Focus.counted a b
      unless c.answer && c.calls == 4*width*width-1 do
        throw (IO.userError s!"unbatched width={width} calls={c.calls}")
    IO.println s!"width={width} batchVisits={visits} allowances={allowed}"
  -- Expanding all producers would need more than 2^50 nodes.
  let shared := repeated 50
  let fail : T := .inter str int
  let allowed := Batch.allowances shared fail 15
  unless Batch.choose shared fail 15 == .quick false && !checkSigned shared fail &&
      allowed ≤ 4*52 do
    throw (IO.userError s!"shared rejection allowances={allowed}")
  IO.println s!"sharedDepth=50 earlyFailure=true allowances={allowed}"
  -- Incompatible inputs should reject before checking long rows.
  let row : R := (List.range 2048).map Directed.raw
  let f := Ty.arrow int row int row
  let g := Ty.arrow str row.reverse int row.reverse
  unless Batch.preview f g 15 == .unsupported && !checkSigned f g do
    throw (IO.userError "incompatible domains")
  let mixed := Ty.union (.pair (Focus.Skew.target 24) (.base .bool))
    (.pair (Focus.Skew.source 24) (.base .bool))
  unless checkSigned (Ty.pair mixed .bottom) (.pair mixed .top) do
    throw (IO.userError "nested mixed reflexivity")

def main : IO Unit := do
  differential
  skew
  scale
