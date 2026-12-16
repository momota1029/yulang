import Yulang.LineBreaking
import Lean.Data.Json

/-! Compare the executable Lean kernel to the Rust preview. Each sample
specifies its expected Unicode opportunities independently of Rust. -/
open Yulang.LineBreaking
open Lean (toJson)

abbrev Sample := List (String × Piece)

private def words : Nat → List Sample
  | 0 => [[]]
  | n+1 => (words n).flatMap fun rest =>
    [("a ", {body := 1, spaces := 1}) :: rest,
     ("bb ", {body := 2, spaces := 1}) :: rest,
     ("c\n", {body := 1, hard := true}) :: rest]

private def bytes (s : Sample) (remaining : Nat) :=
  ((s.take (s.length - remaining)).map (fun x => x.1.utf8ByteSize)).sum

private def expected (w h : Nat) (doc : List Sample) : String := Id.run do
  let ps := doc.map fun s => Paragraph.mk w (s.map Prod.snd)
  let some xss := wrap ps | return "too wide"
  let d := document h xss
  let some pages := d.solve | return "no pages"
  let mut result := ""
  for s in doc, p in ps, xs in xss do
    result := result ++ s!"{xs.map (bytes s)}/{p.cost p.size xs} "
  return result ++ s!"{pages}/{d.cost pages}"

private def check (binary : String) (w h : Nat) (docs : List (List Sample)) : IO Unit := do
  let inputs := docs.map fun doc =>
    let paragraphs := doc.map fun s => String.join (s.map Prod.fst)
    (toJson [toJson w, toJson h, toJson paragraphs]).compress
  let output ← IO.Process.run {cmd := binary, args := #["--check"]}
    (String.intercalate "\n" inputs ++ "\n")
  let lines := output.trimAsciiEnd.toString.splitOn "\n"
  unless lines.length = docs.length do
    throw (IO.userError s!"expected {docs.length} answers, got {lines.length}")
  for doc in docs, actual in lines, input in inputs do
    let want := expected w h doc
    unless actual = want do
      throw (IO.userError s!"{input} Lean={want}, Rust={actual}")

def main (args : List String) : IO Unit := do
  let [binary] := args | throw (IO.userError "expected the path to the typeset example")
  let jp : Sample := [("文",{body := 2}),("字",{body := 2})]
  let empty : Sample := [("",{body := 0})]
  let hard : Sample := [("a  \r\n",{body := 1, spaces := 2, hard := true}),("b",{body := 1})]
  let mut count := 0
  for width in [1:8] do
    for height in [1:6] do
      let docs := [[],[empty],[hard],[jp ++ jp ++ jp],[jp,hard,empty,jp ++ jp]]
      check binary width height docs
      count := count + docs.length
    for n in [1:6] do
      let docs := (words n).map (fun s => [s])
      check binary width 3 docs
      count := count + docs.length
  IO.println s!"Lean and Rust agree on {count} fixed-column layouts."
