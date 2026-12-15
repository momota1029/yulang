import Yulang.MemberCalls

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

private def signature (i : Nat) : Signature 1 Nat :=
  { label := i, layout := .arrow .atom .atom,
    fixed := if i == 2 then none else some InfiniteRowHygiene.emptyRow }

private def mkDB (labels bodies : List Nat) : Option (Decls 1 Nat Nat) := do
  let [x,y,z] := labels | none
  let bundle : Bundle 1 Nat := ⟨17,signature x,signature y,[signature z]⟩
  let header : CompanionInference.Header :=
    ⟨17,(x,.arrow .atom .atom),[(y,.arrow .atom .atom),(z,.arrow .atom .atom)]⟩
  return { db with
    core := { db.core with headers := [header] }
    bundle := fun _ => some bundle
    members := fun impl => bodies.map fun i => (i, .lam .atom
      (if i == 2 then if impl.key == 1 then .request 7 (.var 0) else .var 0
       else .lit (10 + i))) }

private def client (input : Nat) : Source 1 Nat Nat :=
  ⟨[display (.var 0)], .finish (.last
    (.app (.field (.var 0) 2) (.app (.field (.var 0) input) (.lit 9))))⟩

private def observe : (s : OperationalTyping.Shape) →
    PartialEvaluation.Result 1 Nat Nat s → Option (Bool × Nat)
  | .atom, .pure (some x) => some (false, x)
  | .atom, .request mark x _ =>
    if mark = Directed.raw 7 then some (true, x+1) else none
  | _, _ => none

private def expected (d : Decls 1 Nat Nat) (input : Nat) (effect : Bool) :
    Option (Bool × Nat) :=
  match QualifiedExecution.infer d protocol [] [] (client input) with
  | none => none
  | some out => (QualifiedExecution.run d [] out (caller effect) OperationalTyping.Env.nil 1).bind
      (observe _)

private def source (labels bodies : List Nat) (input : Nat) (effect : Bool) : String :=
  let header := labels.map fun i =>
    s!"    our a.member{i}: " ++ (if i == 2 then "[effects] " else "") ++ "value\n"
  let definitions := bodies.map fun i =>
    s!"    our x.member{i} = " ++ (if i == 2 then if effect then "ask::get x" else "x"
      else toString (10 + i)) ++ "\n"
  "act ask:\n    our get: int -> int\nrole ShowCase 'a:\n    type value\n    type effects\n" ++
    String.join header ++ "impl ShowCase int:\n    type value = int\n    type effects = " ++
    (if effect then "[ask]" else "[]") ++ "\n" ++ String.join definitions ++
    s!"our both () = (9.member{input}).member2\n" ++
    (if effect then "catch both(): ask::get x, k -> x + 1\n" else "both()\n")

private def digits (order : List Nat) := String.join (order.map toString)

def main (args : List String) : IO Unit := do
  let [cli] := args | throw (IO.userError "expected a release CLI path")
  IO.println "signature,definitions,input,effect,observation"
  IO.FS.withTempDir fun dir => do
    let path := dir / "members.yu"
    for labels in orders do
      for bodies in orders do
        let some d := mkDB labels bodies | throw (IO.userError "bad header")
        for input in [0,1] do
          for effect in [false,true] do
            let some (sent,x) := expected d input effect | throw (IO.userError "no result")
            let src := source labels bodies input effect
            IO.FS.writeFile path src
            let ty := "both: () -> " ++ (if sent then "[ask] " else "") ++ "int\n"
            for (cmd,flag,stdout) in [("check","--types",ty),
                ("run","--print-roots",s!"run roots [{x}]\n")] do
              let got ← IO.Process.output {cmd := cli, args := #[cmd,flag,path.toString]}
              unless got.exitCode == 0 && got.stdout == stdout && got.stderr.isEmpty do
                throw (IO.userError s!"{src}{cmd}: expected {stdout}, got {got.stdout}{got.stderr}")
            IO.println s!"{digits labels},{digits bodies},{input},{effect},{x}"
      for (bad,diagnostic) in [([0,2],"InconsistentTypes"), ([0,2,2],"Duplicate"),
          ([0,2,3],"Unknown")] do
        let some d := mkDB labels bad | throw (IO.userError "bad header")
        if (QualifiedExecution.infer d protocol [] [] (client 0)).isSome then
          throw (IO.userError "invalid dictionary accepted in Lean")
        IO.FS.writeFile path (source labels bad 0 true)
        let got ← IO.Process.output {cmd := cli, args := #["check","--types",path.toString]}
        unless got.exitCode != 0 && got.stderr.contains diagnostic do
          throw (IO.userError s!"expected {diagnostic}, got {got.stdout}{got.stderr}")
        IO.println s!"{digits labels},{digits bad},0,true,{diagnostic}"
