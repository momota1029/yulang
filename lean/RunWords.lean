import Fresh.FlowProgram

/-! The checked executable, including inference and entry selection, is
    the oracle. Generate the corresponding scripts with no precomputed
    tables of answers. Compare stdout across both i64 boundaries. -/
namespace Fresh.WordProgram.Compare
open Interval.UnionFlow

def numbers : List Int :=
  [-2^63-1, -2^63, -2^63+1, -2, -1, 0, 1, 2, 2^63-2, 2^63-1, 2^63]

def operations : List (String × Op) :=
  [("+",.add),("-",.sub),("*",.mul),("==",.eq),("<",.less),(">",.greater)]

def program (op : Op) (y : Int) : Returns.Program 0 where
  names := [0]
  decl := fun _ => ⟨0,.value (.scalar (.binary 2 op (.read 0) (.lit 1 (.num y))))⟩
  catalog := fun _ => ⟨0,#[]⟩
  steps := fun _ => []
  fuel := 0

def emitCases (expected : Bool) : IO Unit := do
  for (symbol,op) in operations do
    for (y,j) in numbers.zipIdx do
      let name := s!"test{j}"
      unless expected do IO.println s!"my {name} x = x {symbol} ({y})"
      let some file := (FlowProgram.compile (program op y)).1
        | throw (IO.userError s!"no image for x {symbol} {y}")
      let run := vm (install file) id 1
      for x in numbers do
        let .ok (.scalar v) := run 0 (.num x)
          | throw (IO.userError s!"no scalar value for {x} {symbol} {y}")
        IO.println (if expected then showValue v else s!"say: {name} ({x})")

end Fresh.WordProgram.Compare

namespace Fresh.WordControl.Compare
open Interval.UnionFlow

def seq (xs : List Block) : Block := xs.foldr .seq .skip
def put (i : Nat) (x : Rhs) : Block := .act ⟨i,x⟩

/-- Slot 0 holds the accumulator, 1 and 2 the counters and 3 the bound.
    The increment function comes from the inferred image. -/
def range (i : Nat) (body : Block) : Block := seq [
  put i (.literal (.num 1)),
  .scope i (.repeat (seq [
    put 4 (.binary .greater i 3),
    .cond 4 (.leave i) .skip,
    body,
    put i (.call 0 i)]))]

def loops (n : Nat) (mix : Bool) := seq [
  put 0 (.literal (.num 0)), put 3 (.literal (.num n)),
  put 5 (.literal (.num 2)), put 6 (.literal (.num 65521)),
  range 1 (range 2 (seq [
    (if mix then put 7 (.binary .mul 0 5) else put 7 (.read 0)),
    put 7 (.binary .add 7 1), put 7 (.binary .add 7 2),
    (if mix then seq [
      put 4 (.binary .less 7 6),
      .cond 4 (put 0 (.read 7)) (put 0 (.binary .sub 7 6))]
     else put 0 (.read 7))]))]

def resultOf (f : Returns.Exec) (program : Block) : IO Int := do
  let t := emit program
  let mut state : State := ⟨0, fun _ => .bit false, 0⟩
  for k in [:50000] do
    if state.pc = t.size then
      unless k ≤ t.size + state.rewind do throw (IO.userError "invalid control cost")
      let .num total := decode state.regs 0 | throw (IO.userError "expected int")
      return total
    let some s := advance f t 1 state | throw (IO.userError s!"invalid step {k}")
    state := s
  throw (IO.userError "reference loop exceeded test budget")

def emitCases (expected : Bool) : IO Unit := do
  let some file := (FlowProgram.compile (WordProgram.Compare.program .add 1)).1
    | throw (IO.userError "increment missing")
  let f := machine file 1
  for n in [0,1,2,5,20] do
    for mix in [false,true] do
      if expected then
        IO.println (← resultOf f (loops n mix))
      else
        IO.println "say: {"
        IO.println "    my $total = 0"
        IO.println s!"    for i in 1..{n}:"
        IO.println s!"        for j in 1..{n}:"
        if mix then
          IO.println "            my t = $total * 2 + i + j"
          IO.println "            &total = if t < 65521: t else: t - 65521"
        else
          IO.println "            &total = $total + i + j"
        IO.println "    $total"
        IO.println "}"

end Fresh.WordControl.Compare

def main (args : List String) : IO Unit := do
  let expected := args == ["--expected"]
  Fresh.WordProgram.Compare.emitCases expected
  Fresh.WordControl.Compare.emitCases expected
