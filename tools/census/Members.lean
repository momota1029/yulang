import Yulang.MemberCalls
import Yulang.RoleRowHeaders
import Yulang.BindingClauses
import Yulang.MethodBlocks

/-! Compare the linked program to the scalar role path in the CLI.
Change role order, implementation order, routing and projected row
independently. An effectful result is observed by returning payload+1. -/
open Yulang Yulang.UnifiedInference
open DictionaryParameters
open QualifiedExecution (Source)
open QualifiedExecution.MemberCalls (db)
open QualifiedExecution.Call (caller)
open RecursiveExecution.Stream (protocol)
open Roles.Examples (display)

private def orders : List (List Nat) :=
  [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]]

private def signature (i : Nat) : QualifiedExecution.RoleRowHeaders.Method 1 Nat :=
  { label := i, layout := .arrow .atom .atom,
    command := none, arguments := [],
    row := if i == 2 then .associated 5 else .omitted }

-- In block mode the first local aliases the receiver. After the second
-- initializer we introduce another local to test the slot of the result.
private def methodBody (blocks : Bool) (i : Nat) (effect : Bool) : FieldInference.Term 1 Nat Nat :=
  let rhs : FieldInference.Term 1 Nat Nat :=
    if i == 2 then if effect then .request 7 (.var 0) else .var 0
    else .lit (10 + i)
  if blocks then
    FieldInference.Program.inside (.bind (.var 0) (.bind rhs (.bind (.lit 90) (.last (.var 1)))))
  else rhs

private def mkDB (blocks : Bool) (labels bodies : List Nat) : Option (Decls 1 Nat Nat) := do
  let [x,y,z] := labels | none
  let bundle ← QualifiedExecution.RoleRowHeaders.compile
    ⟨17, some 5, signature x, signature y, [signature z]⟩
  let header : CompanionInference.Header :=
    ⟨17,(x,.arrow .atom .atom),[(y,.arrow .atom .atom),(z,.arrow .atom .atom)]⟩
  return { db with
    core := { db.core with headers := [header] }
    bundle := fun _ => some bundle
    members := fun impl => bodies.map fun i =>
      (i, .lam .atom (methodBody blocks i (impl.key == 1))) }

private def client (input : Nat) : Source 1 Nat Nat :=
  ⟨[display (.var 0)], .finish (.last
    (.app (.field (.var 0) 2) (.app (.field (.var 0) input) (.lit 9))))⟩

private def observe (blocks : Bool) : (s : OperationalTyping.Shape) →
    PartialEvaluation.Result 1 Nat Nat s → Option (Bool × Nat)
  | .atom, .pure (some x) => some (false, x)
  | .atom, .request mark x resume => do
    guard (mark = Directed.raw 7)
    if !blocks then return (true, x+1)
    let .pure (some result) := resume (x+1) | none
    return (true, result)
  | _, _ => none

private def inferClient (d : Decls 1 Nat Nat) (input : Nat) (written : Bool) :=
  if written then
    QualifiedExecution.BindingClauses.elaborate d (fun x => if x = 3 then some 0 else none)
      protocol [] [] [⟨0,3,.unary⟩] (client input)
  else QualifiedExecution.infer d protocol [] [] (client input)

private def expected (blocks written : Bool) (d : Decls 1 Nat Nat) (input : Nat) (effect : Bool) :
    Option (Bool × Nat) :=
  match inferClient d input written with
  | none => none
  | some out => if out.requires != [display (.var 0)] then none else
    (QualifiedExecution.run d [] out (caller effect) OperationalTyping.Env.nil 1).bind
      (observe blocks _)

private def source (blocks written : Bool) (labels bodies : List Nat) (input : Nat) (effect : Bool) : String :=
  let header := labels.map fun i =>
    s!"    our a.member{i}: " ++ (if i == 2 then "[effects] " else "") ++ "value\n"
  let definitions := bodies.map fun i =>
    let arg := if blocks then "before" else "x"
    let rhs := if i == 2 then if effect then "ask::get " ++ arg else arg else toString (10 + i)
    s!"    our x.member{i} =" ++ (if blocks then
      "\n        my before = x\n        my chosen = " ++ rhs ++
        "\n        my extra = 90\n        chosen\n"
      else " " ++ rhs ++ "\n")
  "act ask:\n    our get: int -> int\nrole ShowCase 'a:\n    type value\n    type effects\n" ++
    String.join header ++ "impl ShowCase int:\n    type value = int\n    type effects = " ++
    (if effect then "[ask]" else "[]") ++ "\n" ++ String.join definitions ++
    (if written then
      "our first(x:'a) =\n    where 'a: ShowCase\n" ++ s!"    x.member{input}\n" ++
        "our both () = (first 9).member2\n"
    else s!"our both () = (9.member{input}).member2\n") ++
    (if effect then "catch both(): ask::get x, k -> " ++
      (if blocks then "k (x + 1)\n" else "x + 1\n") else "both()\n")

private def digits (order : List Nat) := String.join (order.map toString)

def main (args : List String) : IO Unit := do
  let (cli,blocks,written) ← match args with
    | [cli] => pure (cli,false,false)
    | [cli,"--blocks"] => pure (cli,true,false)
    | [cli,"--where"] => pure (cli,true,true)
    | _ => throw (IO.userError "expected a release CLI path and optional --blocks or --where")
  IO.println "signature,definitions,input,effect,observation"
  IO.FS.withTempDir fun dir => do
    let path := dir / "members.yu"
    for labels in orders do
      for bodies in orders do
        let some d := mkDB blocks labels bodies | throw (IO.userError "bad header")
        for input in [0,1] do
          for effect in [false,true] do
            let some (sent,x) := expected blocks written d input effect | throw (IO.userError "no result")
            let src := source blocks written labels bodies input effect
            IO.FS.writeFile path src
            let helper := if written then "first: 'a -> 'b where 'a: ShowCase(value = 'b)\n" else ""
            let ty := helper ++ "both: () -> " ++ (if sent then "[ask] " else "") ++ "int\n"
            for (cmd,flag,stdout) in [("check","--types",ty),
                ("run","--print-roots",s!"run roots [{x}]\n")] do
              let got ← IO.Process.output {cmd := cli, args := #[cmd,flag,path.toString]}
              unless got.exitCode == 0 && got.stdout == stdout && got.stderr.isEmpty do
                throw (IO.userError s!"{src}{cmd}: expected {stdout}, got {got.stdout}{got.stderr}")
            IO.println s!"{digits labels},{digits bodies},{input},{effect},{x}"
      for (bad,diagnostic) in [([0,2],"InconsistentTypes"), ([0,2,2],"Duplicate"),
          ([0,2,3],"Unknown")] do
        let some d := mkDB blocks labels bad | throw (IO.userError "bad header")
        if (inferClient d 0 written).isSome then
          throw (IO.userError "invalid dictionary accepted in Lean")
        IO.FS.writeFile path (source blocks written labels bad 0 true)
        let got ← IO.Process.output {cmd := cli, args := #["check","--types",path.toString]}
        unless got.exitCode != 0 && got.stderr.contains diagnostic do
          throw (IO.userError s!"expected {diagnostic}, got {got.stdout}{got.stderr}")
        IO.println s!"{digits labels},{digits bad},0,true,{diagnostic}"
