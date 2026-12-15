import Yulang.StoredLists

/-! Check the owner condition in StoredLists.sound and the projection
in StoredLists.split. Move a foreign tag through every position,
including those that the pattern discards. -/
open Yulang.UnifiedInference.ListCases

private def element (i : Nat) (foreign : Bool) : String :=
  (if foreign then "other" else "node") ++ "::text " ++ toString i

def main (args : List String) : IO Unit := do
  let [cli] := args | throw (IO.userError "expected a CLI path")
  let pat : Test := ⟨1, 1, true⟩
  IO.println "length,foreign_index,accepted,middle"
  IO.FS.withTempDir fun dir => do
    let path := dir / "stored-list.yu"
    for n in List.range 7 do
      let indices := List.range n
      let rest := if pat.fits n then (cut pat indices).rest else []
      let middle := String.intercalate ", " (rest.map (element · false))
      for pos in List.range (n + 1) do
        let owners := indices.map (fun i => if i == pos then 1 else 0)
        let ok := owners.all (· == 0)
        let items := String.intercalate ", " (indices.map fun i => element i (i == pos))
        let src := "enum node:
    text int
    paragraph (list node)
enum other = text int
our middle (xs: list node) =
    case xs:
        [first, ..rest, last] -> rest
        [] -> []
        [_] -> []
our caller () = middle [" ++ items ++ "]\n" ++ (if ok then "caller()" else "1") ++ "\n"
        IO.FS.writeFile path src
        let types := "middle: list (node) -> list (node)\ncaller: () -> list (node)\n"
        for (cmd, flag, out) in [("check", "--types", types),
            ("run", "--print-roots", s!"run roots [[{middle}]]\n")] do
          let got ← IO.Process.output {cmd := cli, args := #[cmd,flag,path.toString]}
          unless (if ok then got.exitCode == 0 && got.stdout == out && got.stderr.isEmpty
              else got.exitCode != 0 && got.stderr.contains "InconsistentTypes") do
            throw (IO.userError s!"{src}{cmd}, expected {ok} {out}, got {got.stdout}{got.stderr}")
        let bad := if ok then "" else toString pos
        let result := if ok then s!"[{middle}]" else ""
        IO.println s!"{n},{bad},{ok},\"{result}\""
