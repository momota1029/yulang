import Fresh.EffectStackCost
import Lean.Data.Json

/-! Compile with Lean. Compare every sampled reply with the source
    trace and check the exact logical step at which it becomes visible. -/
namespace Fresh.Effect.Branch.Machine.Export
open Lean (Json toJson)
variable {n : Nat}

def tag (k : String) (v : Json) := Json.mkObj [(k,v)]

def mark (o : Mark n) := Json.mkObj [
  ("parent", toJson o.key.parent),("op",toJson o.key.op),
  ("weight",toJson (List.ofFn o.weight))]

def value : Value → Json
  | .int i => tag "Int" (toJson i)
  | .bit b => tag "Bit" (toJson b)
  | .tag t x => tag "Tag" (toJson (t,value x))

def pat : Pat → Json
  | .bind => .str "Bind"
  | .bit b => tag "Bit" (toJson b)
  | .tag t p => tag "Tag" (toJson (t,pat p))
  | .either p q => tag "Either" (toJson (pat p,pat q))

mutual
  def instr : Instr n → Json
    | .lit v => tag "Lit" (value v)
    | .read i => tag "Read" (toJson i)
    | .seq a b => tag "Seq" (toJson (instr a,instr b))
    | .tag k a => tag "Tag" (toJson (k,instr a))
    | .zero a => tag "Zero" (instr a)
    | .send o x => tag "Send" (toJson (mark o,x != 0))
    | .resume i r => tag "Resume" (toJson (i,r))
    | .cases x t => tag "Cases" (toJson (instr x,table t))
    | .install x a b => tag "Install" (Json.arr #[instr x,toJson (table a),toJson (table b)])

  def table : Table n → List Json
    | .nil => []
    | .cons o p b g tail =>
      Json.mkObj [("target",toJson (o.map mark)),("pattern",pat p),
        ("body",instr b),("guard",test g)] :: table tail

  def test : Option (Instr n) → Json
    | none => .null
    | some g => instr g
end

def steps : Nat → Seg.Config n → Option Nat
  | 0, _ => none
  | fuel+1, q => match Seg.tick q with
    | none => some 1
    | some t => (steps fuel t).map (· + 1)

def sample : Nat → Run n → Seg.Config n → IO Json
  | 0, _, _ => throw (IO.userError "unexamined continuation")
  | depth+1, trace, q => do
    let some fuel := steps 1024 q | throw (IO.userError "step limit")
    let verdict ← match trace, Seg.run fuel q with
      | .ret (some v), some (.ret (some w)) => do
        unless v = w do throw (IO.userError "wrong value")
        pure (tag "Return" (value v))
      | .ask o x k, some (.ask p y r) => do
        unless o = p ∧ x = y do throw (IO.userError "wrong request")
        let mut answers := #[]
        for i in [0,1,7] do
          let next ← sample depth (k i) (Seg.resume {} r i)
          answers := answers.push (toJson (i,next))
        pure (tag "Request" (Json.arr #[mark o,toJson (x != 0),.arr answers]))
      | _, _ => throw (IO.userError "machine disagrees with checked trace")
    return Json.mkObj [("fuel",toJson fuel),("verdict",verdict)]

def program (x : Term n) : IO Unit := do
  let some (_,p) := compile x | throw (IO.userError "case failed inference")
  let expected ← sample 6 (x.run {}) (Seg.start p)
  IO.println (Json.mkObj [("code",instr p),("expected",expected)]).compress

def a : Key := ⟨7,4⟩
def b : Key := ⟨7,5⟩

def pair (x : Term 2) : Term 2 :=
  .handle x root .glob
    (.cons a (some true) (.resume 0 1) none
      (.cons a (some false) (.resume 0 0) none .nil)) Flag.values

def cases : IO Unit := do
  let ra := raw (n := 2) a
  let rb := raw (n := 2) b
  let guard : Term 2 := .isZero (.send rb true)
  let actions : List (Term 2) := [
    .resume 0 1, .var 0, .lit (.int 10),
    .bind (.resume 0 7) (.resume 0 0), .bind (.send rb false) (.resume 0 1)]
  for bit in [true,false] do
    let send : Term 2 := .send ra bit
    let flag : Term 2 := .tagged "flag" (.isZero send)
    program (pair flag)
    program (pair (.tagged "flag" (.lit (.bit bit))))
    program (.casesOf flag (.cons (.either (.tag "flag" (.bit true))
      (.tag "flag" .bind)) (.var 0) (some guard) (.cons .bind (.var 0) none .nil)))
    for z in [root,enter root 0 .hidden,enter (enter root 1 .hidden) 0 .glob] do
      for lit in [none,some true,some false] do
        for g in [none,some guard,some (.lit (.bit false))] do
          for action in actions do
            let input := Term.bind send (.bind (.send rb bit) (.var 1))
            let t := Term.handle input z .glob
              (.cons a lit action g (.cons b none (.resume 0 7) none .nil))
              (.cons .bind (.tagged "normal" (.var 0)) none .nil)
            program t
            program (.handle t root .glob
              (.cons a none (.resume 0 0) none (.cons b none (.resume 0 1) none .nil)) .nil)
  program (n := 2) (.handle (.send ra true) root .glob
    (.cons a none (.handle (.send rb true) root .glob
      (.cons b none (.resume 1 42) none .nil) .nil) none .nil) .nil)

end Fresh.Effect.Branch.Machine.Export

def main : IO Unit := Fresh.Effect.Branch.Machine.Export.cases
