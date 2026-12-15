import Yulang.InheritedRoles

/-! Compare §6.3 reachability with ordinary check/run. Vary every edge
of a 3-cycle independently. Only the root always has an implementation. -/
open Yulang Yulang.UnifiedInference.QualifiedExecution.InheritedRoles

private def enabled (mask i : Nat) := mask.testBit i

private def source (mask implementations : Nat) (written : Bool) : String := Id.run do
  let mut s := ""
  for i in [:3] do
    s := s ++ s!"role R{i} 'a:\n"
    if enabled mask i then s := s ++ s!"    where 'a: R{(i+1)%3}\n"
    s := s ++ s!"    our a.read{i}: int\n"
    if i == 0 || enabled implementations (i-1) then
      s := s ++ s!"impl int: R{i}:\n    our a.read{i} = a+{i}\n"
  let client := if written then "my f (x:'a) =\n    where 'a: R0\n    7"
    else "my f x = x.read0"
  return s ++ client ++ "\nf 7\n"

def main (args : List String) : IO Unit := do
  let [cli] := args | throw (IO.userError "expected CLI")
  IO.println "edges,implementations,written,accepted"
  IO.FS.withTempDir fun dir => do
    let path := dir / "inheritance.yu"
    for mask in [:8] do
      let edges := ((List.range 3).filter (enabled mask)).map (fun i => (i,(i+1)%3))
      let goals := requirements edges [⟨0,[.var 0]⟩]
      for implementations in [:4] do
        let missing := goals.filter (fun g => g.role != 0 && !enabled implementations (g.role-1))
        let ok := missing.isEmpty
        for written in [false,true] do
          let src := source mask implementations written
          IO.FS.writeFile path src
          for (cmd, flag, out) in [("check", "--types", ""), ("run", "--print-roots", "run roots [7]\n")] do
            let got ← IO.Process.output {cmd := cli, args := #[cmd,flag,path.toString]}
            unless (if ok then got.exitCode == 0 && got.stdout == out && got.stderr.isEmpty
                else got.exitCode != 0 && missing.any (fun g =>
                  got.stderr.contains s!"Unknown(\"R{g.role}\")")) do
              throw (IO.userError s!"{src}{cmd}, expected {ok}, got {got.stdout}{got.stderr}")
          IO.println s!"{mask},{implementations},{written},{ok}"
