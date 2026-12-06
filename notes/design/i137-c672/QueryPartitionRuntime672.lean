import QueryPartition672
open Dots.I137.C672

structure Origin where
  file : String
  occurrence : Nat
  input : String
  syntaxInputs : List String
  deriving DecidableEq, BEq, Repr

def base : Origin := ⟨"entry.yu",21,"original UTF-8 雪",[]⟩

def check (label : String) (passed : Bool) : IO Unit := do
  if !passed then throw (IO.userError label)
  IO.println ("PASS " ++ label)

def main : IO Unit := do
  let other := {base with occurrence := 22}
  let altered := {base with input := "altered UTF-8 雪"}
  let selected := {base with syntaxInputs := ["actual operator source"]}
  let missing := {base with file := "different.yu"}
  let tasks : List (Dots.I137.C672.Task Origin) := [
    ⟨other,.done false⟩,
    ⟨base,.needNative⟩,
    ⟨altered,.needNative⟩,
    ⟨selected,.needNative⟩,
    ⟨other,.needNative⟩,
    ⟨base,.needNative⟩,
    ⟨altered,.done true⟩,
    ⟨missing,.done false⟩]
  let requested ← IO.mkRef ([] : List Origin)
  let results ← readSelected tasks (fun k => do
    requested.modify (·++[k])
    if k == base then pure (some true) else
      if k == selected then pure (some false) else pure none)
  let trace ← requested.get
  check "repeated exact query is read once; different occurrence and contents remain separate"
    (trace == [altered,selected,other,base])
  check "same spelled owner under a different exact selected environment cannot borrow its observation"
    (results.lookup base == some (some true) && results.lookup selected == some (some false))
  check "unknown is retained for read keys, unneeded key is absent altogether"
    (results.lookup altered == some none && results.lookup missing == none)
  let see := fun k => (results.lookup k).join
  check "positions and per-query known or unknown values survive the grouped acquisition"
    (scoreAll see tasks == [some false,some true,none,some false,none,some true,some true,some false])
  check "changing just the original occurrence can change only slots demanding it"
    (scoreAll (changedAt see other (some true)) tasks ==
      [some false,some true,none,some false,some true,some true,some true,some false])
  check "an unneeded key cannot change any result, even with a stored definitive answer"
    (scoreAll (changedAt see missing (some true)) tasks == scoreAll see tasks)
