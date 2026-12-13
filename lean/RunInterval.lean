import Fresh.IntervalExport
import Fresh.IntervalNumeric

/-! Differential solver inputs for the Rust interval kernel. -/
namespace Fresh.Interval.Export
open Refine
open Lean (toJson)

-- Export each input variable once, including those only mentioned
-- under a constructor. A closed solvable problem has an empty list.
def witness (cs : Constraints) (solution : Option Assignment) :=
  solution.map fun ρ =>
    (nodes cs).filterMap fun
      | .hole i => some (i,I.rigid (ρ i))
      | _ => none

def sample (fixed : List String) (cs : Constraints) : IO Unit := do
  let v := fun k => fixed.contains k
  let expected := witness cs (Numeric.solve v cs)
  unless witness cs (Numeric.prepare v cs) == expected do
    throw <| IO.userError s!"inconsistent pair witness on {repr cs}"
  unless witness cs (Numeric.memo v cs) == expected do
    throw <| IO.userError s!"inconsistent solvers on {repr cs}"
  let values := expected.map fun pairs => pairs.map fun (i,t) => (i,termJson t)
  IO.println (toJson (problemJson fixed cs,values)).compress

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
  for a in [num, I.atom .rat, .atom .float, bit, .atom .str, .any] do
    for b in [num, I.atom .rat, .atom .float, bit, .atom .str, .any] do
      sample [] [(a,x),(x,b)]
      sample [] [(x,a),(x,b)]
      sample [] [(fn a b,fn x y),(x,b),(y,a)]
      sample [] [(fn a x,fn b y),(x,a),(y,b)]
      for key in ["","x","xx","型"] do
        for fixed in [[],[key]] do
          sample fixed [(.field key a,.field key x),(x,b)]
          sample fixed [(x,.field key a),(x,.field key b)]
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
    let z := I.hole 42
    let related := [(x,wrap y),(x,wrap z),(x,wrap num),(bit,.hole 17)]
    sample fixed related
    sample fixed related.reverse
    sample fixed [(x,fn y bit),(x,fn y num),(num,y)]
    sample fixed [(x,fn num y),(x,fn bit y),(y,wrap num)]
    sample fixed [(fn z y,x),(x,fn z y),(y,.field "nested" bit),(z,num)]
    sample fixed [(I.atom .str,.any)]
  -- Vary each constructor's variance independently and swap the two
  -- upper bounds. Constrain the inner hole from either side.
  let nest := fun a => wrap (.field "slot" a)
  for fixed in [[],["box"],["slot"],["box","slot"]] do
    for a in [num,bit,.any,fn num bit] do
      for b in [num,bit,.any,fn bit num] do
        for extra in [(y,b),(b,y)] do
          sample fixed [(x,nest y),(x,nest a),extra]
          sample fixed [(x,nest a),(x,nest y),extra]

end Fresh.Interval.Export

def main : IO Unit := Fresh.Interval.Export.cases
