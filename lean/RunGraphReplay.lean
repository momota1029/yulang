import Yulang.GraphReplay
import Yulang.PortProjection
import Yulang.CallEmission

/-!
Check that individually plausible alterations of a recorded row do not
survive as a joint certificate. Keep the operation number significant:
two different operations have the same parent here.
-/
namespace Yulang.GraphReplay.Examples
open ProjectedFlow (Pass View)

private def p : Pass where
  incoming := [(0,[1]), (1,[2])]
  next := [(1,[0]), (2,[1])]
  handled := [(1,(5,0))]
  conversions := []
  writes := []
  cells := []
  contracts := [(2, none)]
  seeds := [(2,(5,0)), (2,(5,1))]
  order := [(2,(5,0)), (1,(5,0)), (2,(5,1)), (1,(5,1)), (0,(5,1))]
  visible := [(2,(5,0)), (2,(5,1)), (1,(5,1)), (0,(5,1))]
  exits := [none, none, none, none, none]

private def ports : PortProjection.Tables :=
  ⟨4, [(2,(0,1,0))], [], [], [], [], [], [], [], []⟩

private def b : Boundaries where
  registrations := []
  params := []
  ports := PortProjection.project ports
  forwarded := []
  actions := []
  pureRows := []
  observers := [1]
  roots := [2]
  scans := []
  calls := []
  starts := []
  visits := []
  cuts := []
  interfaces := [(2,[4,2,1],[],[0],[])]
  bounds := []
  history := []
  writes := []

-- An alias redirects the result to row 2. Its original incoming region
-- still contains three rows, and the same open origin must be reachable.
private def v : View where
  row := 0
  root := 2
  rows := []
  tails := [(2,[2])]
  forwarded := []
  region := [2]
  original := [0,1,2]
  ops := [(5,1)]
  returns := [(2,false,[],[((5,0),[2,1],false)],[(5,0)])]

example : check p b [v] = true := by decide +kernel
example : check { p with next := [(1,[0])] } b [v] = false := by decide +kernel
example : check { p with visible := p.visible.tail } b [v] = false := by decide +kernel
example : check { p with handled := [] } b [v] = false := by decide +kernel
example : check { p with cells := [(2,[],[])] } b [v] = false := by decide +kernel
example : check { p with contracts := [(2,some [])] } b [v] = false := by decide +kernel
example : check p { b with observers := [] } [v] = false := by decide +kernel
example : check p { b with roots := [] } [v] = false := by decide +kernel
example : check p { b with ports := PortProjection.project { ports with arrows := [] } }
    [v] = false := by decide +kernel
example : check p { b with forwarded := [(0,[2])] } [v] = false := by decide +kernel
example : check p b [{ v with ops := [(5,0)] }] = false := by decide +kernel
example : check p b [{ v with original := [0,1] }] = false := by decide +kernel
example : check p b [{ v with returns := [] }] = false := by decide +kernel
example : check p b [{ v with returns := [(2,false,[],[],[])] }] = false := by decide +kernel
example : check p b [{ v with returns := [(2,false,[],[((5,0),[2,1],false)],[])] }] = false :=
  by decide +kernel
-- Moving the registration off the projected region and dropping its atom
-- agrees with that region in isolation. The original edges disprove it.
example : check p b [{ v with tails := [(1,[2])], returns := [] }] = false := by decide +kernel

-- A prior cut skips an observer when its outer owner is hidden. Testing
-- only the inner grant, or recording an ordinary successor, must fail.
private def previous : Pass := { p with
  handled := []
  writes := [(2,[0],[3],true)]
  cells := [(2,[0],[3])]
  order := [(2,(5,0)), (0,(5,0)), (2,(5,1)), (0,(5,1))]
  visible := [(0,(5,0)), (0,(5,1))]
  exits := [some [0], none, some [0], none] }

private def prior : Boundaries := { b with history := previous.writes }
example : check previous prior [] = true := by decide +kernel
example : check previous b [] = false := by decide +kernel
example : check { previous with contracts := [(2,none),(3,none)] } prior [] = false :=
  by decide +kernel
example : check { previous with exits := [none,none,none,none] } prior [] = false :=
  by decide +kernel

-- An ordinary call introduces one temporary row joining the caller.
example : CallEmission.check (0,1,0) 2 (some 1) none 2 3 4
    [(2,0)] [(0,2),(1,3),(3,2)] [(3,0,true)] = true := by decide +kernel
example : CallEmission.check (0,1,0) 2 (some 1) none 2 3 4
    [(2,0)] [(0,2),(1,3)] [(3,0,true)] = false := by decide +kernel

end Yulang.GraphReplay.Examples
