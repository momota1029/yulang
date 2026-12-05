import Yulang.GeneralDeclarativeI65I74SurfaceA2I133Goal650

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133

private def file (path text : String) : OriginalFile := ⟨path,text.toUTF8⟩

private def original (files : List OriginalFile) (n : NameWindow) : Option String := do
  let f ← files.find? (·.path == n.site.path)
  String.fromUTF8? (f.bytes.extract n.site.lo n.site.hi)

private def testNames : List (List String) :=
  [[],["mark"],["other"],["mark","other"],["other","mark"],
    ["other","unknown"],["mark","other","unknown"]]

private def methodLine (name arg val : String) : String :=
  "    our x." ++ name ++ arg ++ " = \"" ++ val ++ "\"\n"

private def expected (defaulted : Bool) (names : List String) : List (MethodFaultKind × String) :=
  (if defaulted || names.contains "mark" then [] else [(.missing,"mark")]) ++
  (names.filter (· != "mark")).map (fun s => (.unexpected,s))

/-- Finite matrix independent of selection: both arities, default/no default,
all three child visibilities and differing member counts and orders. -/
def main (args : List String) : IO Unit := do
  let base := args.headD "../notes/design/i133-c650/fixtures"
  let caller ← IO.FS.readFile (base ++ "/caller.yu")
  let left ← IO.FS.readFile (base ++ "/left.yu")
  let good := file "left.yu" left
  let mut total := 0
  for arity in [1,2] do
    let head := if arity == 1 then "acorn" else "flint amber"
    let (binders,argTy,arg) := if arity == 1 then (" 'x:", "()", " u") else (" 'x 'y:", "'y", " y")
    for defaulted in [false,true] do
      let role := "role Marker" ++ binders ++ "\n    our x.mark: " ++ argTy ++ " -> str\n" ++
        (if defaulted then methodLine "mark" arg "既定 琥珀 🦉" else "")
      let core := caller.replace "my coil" (role ++ "\nmy coil")
      let entry := "mod left;\n\n" ++ core
      let loaded := "mod parked;\n\n" ++ entry
      let ordinary := file "entry.yu" entry
      let active := file "entry.yu" loaded
      let q : OriginalOccurrence := ⟨ordinary.path,(entry.splitOn "\n\n").length⟩
      let atLoaded : OriginalOccurrence := ⟨active.path,(loaded.splitOn "\n\n").length⟩
      let before := runPilot650 [ordinary,good] q
      let some (.resolved _) := before | throw (IO.userError "base case must resolve the unrelated call")
      for vis in ["my","our","pub"] do
        for names in testNames do
          let hdr := vis ++ " impl Marker " ++ head
          let text := if names.isEmpty then hdr ++ "\n" else
            hdr ++ ":\n" ++ String.join (names.map (fun n => methodLine n arg "実原本 🌛"))
          let parked := file "parked.yu" text
          let source := [active,good,parked]
          let some faults := readMethodFaults source atLoaded
            | throw (IO.userError ("load matrix fell out of static fragment: " ++ text))
          let seen := faults.map (fun x => (x.kind,x.method.name))
          unless seen == expected defaulted names &&
              faults.all (fun x => x.implementation.site.path == parked.path &&
                [x.role,x.implementation,x.signature,x.method].all (fun n => original source n == some n.name)) do
            throw (IO.userError ("unexpected static matrix output: " ++ text ++ reprStr seen))
          unless runPilot650 [ordinary,good,parked] q == before do
            throw (IO.userError ("unloaded payload perturbed the report: " ++ text))
          total := total + 1
  unless total == 84 do throw (IO.userError "wrong matrix cardinality")
  IO.println ("PASS " ++ toString total ++ " full source-bundle matrix cases")
