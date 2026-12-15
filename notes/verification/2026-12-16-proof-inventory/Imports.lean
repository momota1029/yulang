import Lean.Elab.Import

/-- Read the import header with the repository's Lean parser, without
elaborating the body or requiring a prebuilt object for each audit. -/
def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let path := line.trimAscii.toString
    let (imports, _, messages) ← Lean.Elab.parseImports (← IO.FS.readFile path) path
    if messages.hasErrors then throw (IO.userError s!"invalid imports in {path}")
    IO.println (String.intercalate "\t" (path :: imports.toList.map (·.module.toString)))
