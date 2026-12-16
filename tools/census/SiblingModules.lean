import Yulang.SiblingFiles
import Yulang.QualifiedCall

/-! Compare name resolution and the resulting execution, using separate
files and actual Yulang imports on the CLI side. Both engines must also
reject a bad initializer in a module never mentioned by the client. -/
open Yulang UnifiedInference QualifiedExecution
open SiblingModules
open RecursiveExecution.Stream (protocol)

private abbrev UnitSrc := SiblingFiles.Parsed 1 Nat Nat
private abbrev Expr := FieldInference.Term 1 Nat Nat

private def observe : (s : OperationalTyping.Shape) → PartialEvaluation.Result 1 Nat Nat s → Option Nat
  | .atom, .pure (some v) => some v
  | _, _ => none

private def origin : UnitSrc :=
  ⟨0, [], [⟨0,none,.lit 19⟩, ⟨1,some false,.lit 11⟩, ⟨2,some true,.lam .atom (.var 0)⟩]⟩

private def relay (wide : Bool) : UnitSrc :=
  ⟨0, [.named "origin" 1 1 (some wide), .named "origin" 2 2 (some true)],
    [⟨0,none,.lit 33⟩, ⟨3,some false,.app (.var 2) (.var 1)⟩]⟩

private def other (broken : Bool) : UnitSrc :=
  ⟨0, [], [⟨1,some false,.lit 22⟩, ⟨0,none,if broken then .var 9 else .lit 33⟩]⟩

private inductive Layout where
  | normal | missing | conflict
  deriving BEq

private def evaluate (wide broken nested : Bool) (layout : Layout) (entry : UnitSrc) (client : Expr) : IO (Option Nat) := do
  let names := ["origin","relay","other"]
  let root : FileSearch.File UnitSrc := ⟨0,fun k => if k ∈ names then some false else none,entry⟩
  let whereRelay : FileSearch.Path := if nested then ⟨["entry","relay"], "mod"⟩ else ⟨[], "relay"⟩
  let disk : FileSearch.Disk UnitSrc := fun path =>
    if path == ⟨[], "origin"⟩ then some ⟨1, fun _ => none, origin⟩
    else if path == whereRelay then some ⟨2, fun _ => none, relay wide⟩
    else if path == ⟨[], "other"⟩ && layout != .missing then some ⟨3, fun _ => none, other broken⟩
    else if path == ⟨["entry"], "other"⟩ && layout == .conflict then some ⟨4, fun _ => none, other broken⟩
    else none
  let some out := SiblingFiles.infer disk ⟨[], "entry"⟩ root names Call.db protocol [] [] [] client
    | return none
  let some result := QualifiedExecution.run Call.db [] out (Call.caller false) OperationalTyping.Env.nil 1
    | throw (IO.userError "dictionary link failed")
  let some v := observe _ result | throw (IO.userError "expected a scalar result")
  return some v

private structure Trial where
  label : String
  imports : List (String × Import String)
  localValue : Bool := false
  expr : String := "v"
  client : Expr := .var 1
  broken : Bool := false
  layout : Layout := .normal
  expected : Option Nat := some 11
  error : String := ""

private def trials : List Trial :=
  let a := ("origin::*", Import.glob "origin" [])
  let b := ("relay::*", Import.glob "relay" [])
  let c := ("other::*", Import.glob "other" [])
  let x := ("origin::v", Import.named "origin" 1 1 none)
  let y := ("relay::v", Import.named "relay" 1 1 none)
  [{label := "diamond", imports := [a,b]},
   {label := "repeat", imports := [x,y]},
   {label := "conflict", imports := [a,c], expected := none, error := "Ambiguous(\"v\")"},
   {label := "unused", imports := [a,c], expr := "99", client := .lit 99, expected := some 99},
   {label := "without", imports := [a,("other::* without v",.glob "other" [1])]},
   {label := "other", imports := [("origin::* without v",.glob "origin" [1]),c], expected := some 22},
   {label := "local", imports := [a,c], localValue := true, expected := some 9},
   {label := "named", imports := [x,c]},
   {label := "collision", imports := [x], localValue := true,
     expected := none, error := "Duplicate(\"v\")"},
   {label := "private", imports := [("origin::hidden",.named "origin" 0 0 none)],
     expr := "99", client := .lit 99, expected := none, error := "Unknown(\"hidden\")"},
   {label := "alias", imports := [("relay::saved as v",.named "relay" 3 1 none)]},
   {label := "missing_file", imports := [x], layout := .missing, expected := none,
     error := "ModuleLoad(Missing("},
   {label := "conflicting_files", imports := [x], layout := .conflict, expected := none,
     error := "ModuleLoad(Conflict("},
   {label := "unused_module", imports := [x], broken := true, expected := none,
     error := "Unknown(\"missing\")"}]

private def trial (cli : String) (dir : System.FilePath) (t : Trial)
    (wide reverse call : Bool) : IO Unit := do
  let imports := if reverse then t.imports.reverse else t.imports
  let extra := if call then [("relay::ident as invoke", Import.named "relay" 2 4 none)] else []
  let values := if t.localValue then [Value.mk 1 none (.lit 9)] else []
  let body : Expr := if call then .app (.var 4) t.client else t.client
  let entry : UnitSrc := ⟨0, (imports ++ extra).map Prod.snd, values⟩
  let want ← evaluate wide t.broken reverse t.layout entry body
  unless want == t.expected do throw (IO.userError s!"Lean {t.label}: {want} vs {t.expected}")
  let uses := String.join ((imports ++ extra).map fun item => "use " ++ item.1 ++ ";\n")
  let src := "mod origin;\nmod relay;\nmod other;\n" ++ uses ++
    (if t.localValue then "my v=9\n" else "") ++ (if call then "invoke " else "") ++ t.expr ++ "\n"
  let file := dir / "entry.yu"
  IO.FS.writeFile file src
  let otherFile := dir / "other.yu"
  let second := dir / "entry" / "other.yu"
  if ← second.pathExists then IO.FS.removeFile second
  if ← otherFile.pathExists then IO.FS.removeFile otherFile
  if t.layout == .conflict then IO.FS.writeFile second "our v=22\nmy spare=33\n"
  if t.layout != .missing then
    IO.FS.writeFile otherFile ("our v=22\nmy spare=" ++ (if t.broken then "missing" else "33") ++ "\n")
  for (cmd, flag) in [("check","--types"),("run","--print-roots")] do
    let got ← IO.Process.output {cmd := cli, args := #[cmd, flag, file.toString]}
    let ok := match want with
      | none => got.exitCode == 1 && got.stdout.isEmpty && got.stderr.contains t.error
      | some i => got.exitCode == 0 && got.stderr.isEmpty &&
        (cmd == "check" || got.stdout == s!"run roots [{i}]\n")
    unless ok do throw (IO.userError s!"{t.label} {cmd} expected {want} {t.error}\n{src}{got.stdout}{got.stderr}")
  IO.println s!"{t.label},{wide},{reverse},{call},{(want.map toString).getD "rejected"}"

def main (args : List String) : IO Unit := do
  let [cli] := args | throw (IO.userError "expected CLI path")
  IO.println "case,pub,reverse,call,root"
  IO.FS.withTempDir fun dir => do
    IO.FS.writeFile (dir / "origin.yu") "my hidden=19\nour v=11\npub ident x=x\n"
    for wide in [false,true] do
      IO.FS.createDirAll (dir / "entry" / "relay")
      let via : UnitSrc := ⟨1,[.named "relay" 1 1 none],[]⟩
      let direct : UnitSrc := ⟨1,[.named "origin" 1 1 none],[]⟩
      unless (← evaluate wide false false .normal via (.var 1)) == (if wide then some 11 else none) &&
          (← evaluate wide false false .normal direct (.var 1)) == none do
        throw (IO.userError "wrong cross-band visibility")
      for reverse in [false,true] do
        let path := if reverse then dir / "entry" / "relay" / "mod.yu" else dir / "relay.yu"
        IO.FS.writeFile path ((if wide then "pub" else "our") ++
          " use origin::v;\npub use origin::ident;\nmy spare=33\nour saved=ident v\n")
        for call in [false,true] do
          for t in trials do trial cli dir t wide reverse call
        IO.FS.removeFile path
