import Fresh.EffectStackCost
import Lean.Data.Json

/-! Wire format for compiled actions and source values. -/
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
    | .resumeVar i j => tag "ResumeVar" (toJson (i,j))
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

end Fresh.Effect.Branch.Machine.Export
