import Seam664

open I137Prefix661 I137Prefix663 Seam664

private def expect (msg : String) (b : Bool) : IO Unit := do
  unless b do throw (IO.userError msg)
  IO.println ("PASS " ++ msg)

private def splitSource (s : String) : String × String :=
  let parts := s.splitOn "\n"
  (String.intercalate "\n" (parts.dropLast.dropLast) ++ "\n",
    (parts.dropLast.getLast?.getD "") ++ "\n")

private def run (s : State) (xs : List Char) : Option State := readScoped xs.length s xs

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected original C661 fixture directory")
  for n in ["entry","extra-space","utf8-prefix","unselectable","field-entry","companion-entry"] do
    let raw ← IO.FS.readBinFile (dir ++ "/" ++ n ++ ".yu")
    let some s := String.fromUTF8? raw | throw (IO.userError "fixture must decode exactly")
    let (p,t) := splitSource s
    let a := run initial s.toList
    let b := run initial t.toList
    expect (n ++ ": original LF seam and byte-exact positive whole scan")
      ((p ++ t).toUTF8 == raw && incomingRootScoped p.toList &&
        (p ++ t).toList == p.toList ++ t.toList && a == b && a == some initial)
  for (tag, pre) in
      [("ordinary line", "// 日本 /* fake\r\n"),
       ("nested block", "/* 日 /* nested */ β */\n"),
       ("quote under delimiter", "({s: \"/* 日 ]\"})\n"),
       ("normal escape", "my note = \"a\\n\"\n")] do
    for (description,t,expected) in
        [("balanced partial call","(x).render (y)",some initial),
         ("underclosed group","(x",some ⟨.code,[')']⟩),
         ("unexpected closer",")",none),
         ("scoped quote excludes percent","\"a%b\"",none),
         ("returns in block","/* open",some ⟨.block 0,[]⟩)] do
      expect (tag ++ " / " ++ description)
        (incomingRootScoped pre.toList &&
          run initial (pre ++ t).toList == expected && run initial t.toList == expected)
  expect "unprotected seam admits different lexical state"
    (run initial ['/', '*'] == some ⟨.block 0,[]⟩ &&
      run initial ['/'] == some initial && run initial ['*'] == some initial)
