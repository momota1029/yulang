import SelectedInputs672
open SelectedInputs672

def must (label : String) (ok : Bool) : IO Unit := do
  if !ok then throw (IO.userError label)
  IO.println ("PASS " ++ label)

def changeSite (v : Input) : Input :=
  {v with imported := v.imported.map (fun op => {op with site := op.site+1})}
def changeBytes (v : Input) : Input := {v with source := v.source ++ " "}
def changeDepBytes (v : Input) : Input :=
  {v with resolvedDeps := v.resolvedDeps.map (fun (name, raw) => (name,raw ++ "\n"))}

def main : IO Unit := do
  must "same caller label and same original bytes" (weakView sealed == weakView withNamedSuffix)
  must "name is absent from the sealed table" (!operatorPresent sealed "render")
  must "same label has a named suffix in the populated table" (operatorPresent withNamedSuffix "render")
  must "same spelling and parse input but different provider site" (!fullGate withNamedSuffix (changeSite withNamedSuffix))
  must "changed dependency bytes not hidden by otherwise identical table" (!fullGate withNamedSuffix (changeDepBytes withNamedSuffix))
  must "changed original bytes" (!fullGate withNamedSuffix (changeBytes withNamedSuffix))
  must "independent labels over exact equal inputs cannot deny the relation"
    (fullGate withNamedSuffix {withNamedSuffix with label := 17})
