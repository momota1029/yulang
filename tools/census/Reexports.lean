import Yulang.Reexports
import Yulang.QualifiedCall

/-! A single origin, a relay and an entry module. Distinct qualified
names are interned into the same client namespace after path resolution.
Check the in-band CLI and the interface exported to another band. -/
open Yulang FileSearch UnifiedInference QualifiedExecution
open RecursiveExecution.Stream (protocol)

private abbrev Module := File (FileModules.Body 1 Nat Nat)

private def leaf : Module := ⟨1, fun _ => none,
  [⟨0,false,.lit 19⟩, ⟨1,true,.lit 11⟩, ⟨2,true,.lam .atom (.var 0)⟩]⟩

private def observe : (s : OperationalTyping.Shape) → PartialEvaluation.Result 1 Nat Nat s → Option Nat
  | .atom, .pure (some v) => some v
  | _, _ => none

private def expect (aliases : List Reexports.Alias) (external : Bool)
    (name : Nat) (call : Bool) : IO (Option Nat) := do
  let root : Module := ⟨0, fun k => if k == "origin" then some true else none, []⟩
  let disk := fun p : Path => if p == ⟨[], "origin"⟩ then some leaf else none
  let client : FieldInference.Term 1 Nat Nat :=
    if call then .app (.var name) (.lit 75) else .var name
  let some out := Reexports.infer disk ⟨[], "start"⟩ root ["origin"] (· == 2) aliases
      external client Call.db protocol [] [] [] | return none
  let some r := QualifiedExecution.run Call.db [] out (Call.caller false) OperationalTyping.Env.nil 1
    | throw (IO.userError "accepted a reexport without an execution result")
  let some v := observe _ r | throw (IO.userError "accepted a reexport without a scalar value")
  return some v

private def vis (wide : Bool) := if wide then "pub" else "our"

private def check (cli : String) (path : System.FilePath) (src types diagnostic : String)
    (v : Option Nat) : IO Unit := do
  IO.FS.writeFile path src
  for (cmd,flag) in [("check","--types"),("run","--print-roots")] do
    let got ← IO.Process.output {cmd := cli, args := #[cmd, flag, path.toString]}
    let ok := match v with
      | some value => diagnostic.isEmpty && got.exitCode == 0 && got.stderr.isEmpty &&
          got.stdout == (if cmd == "check" then types else s!"run roots [{value}]\n")
      | none => !diagnostic.isEmpty && got.exitCode == 1 && got.stdout.isEmpty &&
          got.stderr.contains diagnostic
    unless ok do
      throw (IO.userError s!"{src}{cmd} expected {v} {types}{diagnostic} got {got.stdout}{got.stderr}")

private def row (v : Option Nat) := v.map toString |>.getD "rejected"

private def trial (cli probe : String) (path : System.FilePath) (call relay directFirst wide trailing : Bool)
    (mode : String) : IO Unit := do
  let target := if call then "identity" else "v"
  let key := if call then 2 else 1
  let ty := if call then "'a -> 'a" else "int"
  let source := if directFirst then "origin::" ++ target else "relay::saved"
  let (extra, other, diagnostic) := match mode with
    | "duplicate" => (source, if directFirst then key else 3, "")
    | "diamond" => if directFirst then ("relay::saved",3,"") else ("origin::" ++ target,key,"")
    | "missing" => ("origin::missing",5,"Unknown(\"missing\")")
    | "private" => ("origin::hidden",0,"Unknown(\"hidden\")")
    | "conflict" => (if call then "origin::v" else "origin::identity",
        if call then 1 else 2, "Duplicate(\"answer\")")
    | _ => ("",0,"")
  let aliases : List Reexports.Alias :=
    [⟨key,3,relay⟩, ⟨if directFirst then key else 3,4,wide⟩] ++
      if extra.isEmpty then [] else [⟨other,4,!wide⟩]
  let first := s!"{vis wide} use {source} as answer\n"
  let second := if extra.isEmpty then "" else s!"{vis (!wide)} use {extra} as answer\n"
  let read := if call then "answer 75\n" else "answer\n"
  let src := s!"pub mod origin;\npub mod relay:\n    {vis relay} use origin::{target} as saved\n" ++
    (if trailing then read ++ first ++ second else first ++ second ++ read)
  let types := s!"origin::v: int\norigin::identity: 'a -> 'a\nrelay::saved: {ty}\nanswer: {ty}\n"
  let result ← expect aliases false 4 call
  let outside ← expect aliases true 4 call
  let want := some (if call then 75 else 11)
  let valid := diagnostic.isEmpty
  unless result == (if valid then want else none) &&
      outside == (if valid && (wide || !extra.isEmpty) then want else none) do
    throw (IO.userError s!"unexpected alias result {result}/{outside} in {src}")
  if valid then
    unless (← expect aliases true key call) == (if call then want else none) &&
        (← expect aliases true 3 call) == (if relay then want else none) do
      throw (IO.userError s!"reexport changed source or relay visibility in {src}")
  check cli path src types diagnostic result
  if valid then
    let origin ← expect aliases true 2 true
    let saved ← expect aliases true 3 call
    let expected := (if origin.isSome then "origin::identity: 'a -> 'a\n" else "") ++
      (if saved.isSome then s!"relay::saved: {ty}\n" else "") ++
      (if outside.isSome then s!"answer: {ty}\n" else "")
    let got ← IO.Process.output {cmd := probe, args := #[path.toString]}
    unless got.exitCode == 0 && got.stderr.isEmpty && got.stdout == expected do
      throw (IO.userError s!"{src}expected external {expected}, got {got.stdout}{got.stderr}")
  IO.println s!"{target},{vis relay},{source},{vis wide},{trailing},{mode},{row result},{row outside}"

def main (args : List String) : IO Unit := do
  let [cli,probe] := args | throw (IO.userError "expected CLI and external value probe paths")
  IO.println "target,relay,source,width,trailing,mode,root,external"
  IO.FS.withTempDir fun dir => do
    IO.FS.writeFile (dir / "origin.yu") "my hidden=19\nour v=11\npub identity x=x\n"
    for call in [false,true] do
      for mask in [:16] do
        for mode in ["single","duplicate","diamond"] do
          trial cli probe (dir / "start.yu") call (mask.testBit 0) (mask.testBit 1)
            (mask.testBit 2) (mask.testBit 3) mode
      for mode in ["missing","private","conflict"] do
        trial cli probe (dir / "start.yu") call false false false false mode
