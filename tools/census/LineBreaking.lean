import Yulang.JointLayout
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

private def joint (w h : Nat) (doc : List Sample) : String := Id.run do
  let ps := doc.map fun s => s.map Prod.snd
  if ps.flatten.any (fun x => x.body > w) then return "too wide"
  let paper := Yulang.JointLayout.Paper.ofParagraphs w h ps
  let some lines := paper.solve | return "no pages"
  let mut remaining := paper.parts.length
  let mut rows := 0
  let mut pages : Array Nat := #[]
  let mut result := ""
  let mut rest := lines
  for s in doc do
    remaining := remaining - s.length
    let mut ends : Array Nat := #[]
    let mut x := 0
    for line in rest do
      rows := rows+1
      if line.page then
        pages := pages.push rows
        rows := 0
      ends := ends.push (bytes s (line.remaining - remaining))
      x := x + line.horizontal
      if line.remaining == remaining then break
    result := result ++ s!"{ends.toList}/{x} "
    rest := rest.drop ends.size
  return result ++ s!"{pages.toList}/{(lines.map (·.vertical)).sum}"

private def check (binary : String) (w h : Nat) (docs : List (List Sample)) (both := false) : IO Unit := do
  let inputs := docs.map fun doc =>
    let paragraphs := doc.map fun s => String.join (s.map Prod.fst)
    (toJson [toJson w, toJson h, toJson paragraphs]).compress
  let output ← IO.Process.run {cmd := binary, args := #[if both then "--check-joint" else "--check"]}
    (String.intercalate "\n" inputs ++ "\n")
  let lines := output.trimAsciiEnd.toString.splitOn "\n"
  unless lines.length = docs.length do
    throw (IO.userError s!"expected {docs.length} answers, got {lines.length}")
  for doc in docs, actual in lines, input in inputs do
    let want := (if both then joint else expected) w h doc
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

  let mut simultaneous := 0
  for width in [1:6] do
    for height in [1:6] do
      let mut docs := [[], [empty], [hard], [jp ++ jp ++ jp], [jp,hard,empty,jp ++ jp]]
      for a in [1:5] do
        for b in [1:8] do
          let para := fun n => List.replicate n ("字", {body := 2 : Piece})
          docs := [para a, para b, para a] :: docs
      check binary width height docs true
      simultaneous := simultaneous + docs.length
    for n in [1:6] do
      let docs := (words n).map (fun s => [s])
      check binary width 2 docs true
      simultaneous := simultaneous + docs.length
  IO.println s!"Lean and Rust agree on {simultaneous} joint layouts."
