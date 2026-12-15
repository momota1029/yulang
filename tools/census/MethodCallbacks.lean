import Yulang.MethodCallbacks

/-! Compare closed operation bounds at both sides of a role method.
The argument may be pure. A member which calls it without a handler
must account for every declared operation even if a client is pure. -/

open Yulang Yulang.UnifiedInference.QualifiedExecution.MethodCallbacks

private def source (style request : Nat) (handles declares : Bool) : String :=
  let row := if declares then "[ask] " else ""
  let body := if handles then
    "catch f():
        ask::get(), k -> b.v
        ask::ping(), k -> b.v + 1"
    else "f()"
  let action := match request with
    | 0 => "8"
    | 1 => "ask::get()"
    | _ => "ask::ping()"
  let head := match style with
    | 0 => "b.visit"
    | 1 => "later b"
    | _ => "probe b"
  let call := head ++ " (\\_ -> " ++ action ++ ")"
  let expr := if declares then
    "catch " ++ call ++ ":
    ask::get(), k -> 12
    ask::ping(), k -> 13"
    else call
  "act ask:
    our get: () -> int
    our ping: () -> int
role Visit 'a:
    our a.visit: (() -> [ask] int) -> " ++ row ++ "int
struct box {v:int}
impl box: Visit:
    our b.visit f = " ++ body ++ "
our later b = b.visit
our probe b (f: () -> [ask] int) = b.visit f
my b = box {v:5}
" ++ expr ++ "\n"

def main (args : List String) : IO Unit := do
  let [cli] := args | throw (IO.userError "expected a CLI path")
  let keys : List Nat := [1,2]
  let offered : Directed.Row 1 Nat := keys.map Directed.raw
  let bd : OperationalTyping.Boundary 1 Nat := .protect 0 keys.contains
  IO.println "style,request,handles,declares,accepted"
  IO.FS.withTempDir fun dir => do
    let path := dir / "callbacks.yu"
    for handles in [true,false] do
      let escaped := Directed.residual (if handles then keys else []) offered
      for declares in [false,true] do
        let allowed := if declares then keys else []
        let ty := "'a -> (() -> ['e[ask]] int) -> " ++
          (if declares then "[ask] " else "") ++ "int where 'a: Visit\n"
        let types := "later: " ++ ty ++ "probe: " ++ ty
        for request in [0,1,2] do
          let actual : Directed.Row 1 Nat := if request == 0 then [] else [Directed.raw request]
          let ok := admits keys (bd.row actual) && admits allowed escaped
          let result := if request == 0 then 8 else (if handles then 4 else 11) + request
          for style in [0,1,2] do
            let src := source style request handles declares
            IO.FS.writeFile path src
            for (cmd, flag, out) in [("check", "--types", types),
                ("run", "--print-roots", s!"run roots [{result}]\n")] do
              let got ← IO.Process.output {cmd := cli, args := #[cmd,flag,path.toString]}
              unless (if ok then got.exitCode == 0 && got.stdout == out && got.stderr.isEmpty
                  else got.exitCode != 0 && got.stderr.contains "InconsistentTypes") do
                throw (IO.userError s!"{src}{cmd}, expected {ok}, got {got.stdout}{got.stderr}")
            IO.println s!"{style},{request},{handles},{declares},{ok}"
