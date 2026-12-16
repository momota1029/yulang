import Yulang.Pagination

/-! Compare the proved suffix table to the Rust implementation, including
every chosen page height. Each batch is small enough for the process pipes. -/
open Yulang.Pagination

private def problems : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (problems n).flatMap fun xs =>
    match xs with
    | [] => [[1]]
    | h :: t => [1 :: xs, (h+1) :: t]

private def check (binary : String) (cap : Nat) (docs : List (List Nat)) : IO Unit := do
  let input := docs.map fun ns => String.intercalate " " ((cap :: ns).map toString)
  let output ← IO.Process.run {cmd := binary} (String.intercalate "\n" input ++ "\n")
  let lines := output.trimAsciiEnd.toString.splitOn "\n"
  unless lines.length == docs.length do
    throw (IO.userError s!"expected {docs.length} answers, got {lines.length}")
  for ns in docs, actual in lines do
    let d : Document := ⟨cap,ns⟩
    let expected := match d.solve with
      | none => "no solution"
      | some xs => s!"pages={xs} cost={d.cost xs}"
    unless expected == actual do
      throw (IO.userError s!"capacity={cap}, paragraphs={ns}, Lean={expected}, Rust={actual}")

def main (args : List String) : IO Unit := do
  let [binary] := args | throw (IO.userError "expected the path of the paginate example")
  let mut count := 0
  for n in [:9] do
    let docs := problems n
    for cap in [1:10] do
      check binary cap docs
      count := count + docs.length
  check binary 6 [[3,4,6]]
  check binary 4294967295 [[1]]
  IO.println s!"Lean and Rust agree on {count + 2} fixed-line layouts."
