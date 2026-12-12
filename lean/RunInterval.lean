import Fresh.IntervalExport
import Fresh.IntervalMemoSolver

/-! Differential solver inputs for the Rust interval kernel. -/
namespace Fresh.Interval.Export
open Refine
open Lean (toJson)

def sample (fixed : List String) (cs : Constraints) : IO Unit := do
  let v := fun k => fixed.contains k
  let expected := (Rigid.solve v cs).isSome
  unless (Rigid.Memo.solve v cs).isSome == expected do
    throw <| IO.userError s!"inconsistent solvers on {repr cs}"
  IO.println (toJson (problemJson fixed cs,expected)).compress

def cases : IO Unit := do
  let x := I.hole 0
  let y := I.hole 1
  let num := I.atom .int
  let bit := I.atom .bool
  let wrap := I.field "box"
  let fn := I.arr
  let terms := [x,y,num,bit,I.any,wrap x,wrap y,wrap num,wrap .any,
    fn x num,fn bit y,fn (wrap x) y,fn y (wrap x)]
  sample [] []
  for fixed in [[],["box"]] do
    for a in terms do
      for b in terms do
        sample fixed [(a,x),(x,b)]
    for a in terms do
      sample fixed [(x,wrap a),(x,wrap num),(y,bit)]
      sample fixed [(fn x y,fn num a),(fn bit num,fn x y)]
      sample fixed [(x,fn a y),(y,wrap x)]
      sample fixed [(x,fn num (wrap y)),(x,fn a (wrap num)),(bit,y)]
    sample fixed [(x,wrap (fn num y)),(x,wrap (fn y bit))]
    sample fixed [(x,wrap (wrap x))]
    sample fixed [(wrap .any,x),(x,wrap bit)]
    sample fixed [(x,fn x .any)]
    sample fixed [(x,fn y y),(fn y y,x),(y,wrap y)]
    sample fixed [(x,fn y y),(fn y y,x),(y,wrap num)]
    sample fixed [(x,fn num (wrap y)),(x,fn bit (wrap num))]

end Fresh.Interval.Export

def main : IO Unit := Fresh.Interval.Export.cases
