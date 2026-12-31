import Yulang.StructuralFocusSkew
import Yulang.DemandDagPolar

/-!
Compare the signed reference checker with both observers of the focused
scan on every ordered pair in one deterministic finite corpus. A fallback
case is a comparison that actually invoked general search at least once.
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
  IO.println s!"fallback={fallbackYes+fallbackNo} accepted={fallbackYes} rejected={fallbackNo}"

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

def main : IO Unit := do
  differential
  skew
