import PrefixLinear663

open I137Prefix661 PrefixExplain663 PrefixLinear663

inductive Snapshot where
  | accepted (s : State)
  | blocked (byte scalar : Nat) (reason : Reason)
  deriving DecidableEq, Repr

private def snapshot : Except Block State → Snapshot
  | .ok s => .accepted s
  | .error b => .blocked (byteOffset b) b.left.length b.reason

private def require (label : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError label)
  IO.println ("PASS " ++ label)

private def terminalPrefix (s : String) : List Char :=
  (String.intercalate "\n" ((s.splitOn "\n").dropLast.dropLast) ++ "\n").toList

private def body (n : Nat) : List Char :=
  (String.join (List.replicate n "/* 日 /* β */ x */\n")).toList ++
    ("my spare = " ++ String.ofList ['"','\\','"','x','"','\n']).toList

private def measured (r : Nat → State → List Char → Except Block State)
    (size : Nat) (xs : List Char) : IO (Nat × Snapshot) := do
  let start ← IO.monoNanosNow
  let result := snapshot (r size initial xs)
  -- Use the result before the end timestamp.
  let _ := (toString (repr result)).length
  let end' ← IO.monoNanosNow
  return (end'-start,result)

def main (args : List String) : IO Unit := do
  let [older,newer] := args | throw (IO.userError "fixture roots expected")
  for (dir,label) in [(older,"entry"),(newer,"prefix-lone-target"),
                       (newer,"prefix-good-target"),(newer,"prefix-unicode-target")] do
    let s ← IO.FS.readFile (dir ++ "/" ++ label ++ ".yu")
    let chars := terminalPrefix s
    let slow := snapshot (explain chars.length initial chars)
    let fast := snapshot (explainFast chars.length initial chars [])
    require (label ++ ": exact full-prefix explanation") (slow == fast)
    IO.println s!"SOURCE {label}: {repr fast}"
  for n in [50,150,350,650] do
    let xs := body n
    let count := xs.length
    let (t0,a) ← measured explain count xs
    let (t1,b) ← measured (fun sz s ys => explainFast sz s ys []) count xs
    require ("synthetic scalar tape " ++ toString count) (a == b)
    IO.println s!"LOCAL {count} scalars {t0} / {t1} ns"
