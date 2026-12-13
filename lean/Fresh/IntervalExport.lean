import Fresh.IntervalRigidSolver
import Lean.Data.Json

/-! Encode the open structural inequalities that both interval
    solvers receive. Labels stay strings even when numeric. -/
namespace Fresh.Interval.Export
open Refine
open Lean (Json toJson)

def tag (key : String) (value : Json) := Json.mkObj [(key,value)]

def termJson : I → Json
  | .hole i => tag "Hole" (toJson i)
  | .any => .str "Any"
  | .atom .int => tag "Atom" (.str "Int")
  | .atom .str => tag "Atom" (.str "Str")
  | .atom .bool => tag "Atom" (.str "Bool")
  | .atom .rat => tag "Atom" (.str "Rat")
  | .atom .float => tag "Atom" (.str "Float")
  | .field k a => tag "Field" (.arr #[toJson k,termJson a])
  | .arr a b => tag "Arr" (.arr #[termJson a,termJson b])

def problemJson (fixed : List String) (cs : Constraints) := Json.mkObj [
  ("inequalities",toJson (cs.map fun (l,r) => (termJson l,termJson r))),
  ("invariant",toJson fixed)]

end Fresh.Interval.Export
