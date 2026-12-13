import Fresh.ScriptConfig

/-! The VM parses each document inside the same loop. The oracle
    looks up values in a separate entry list per section. -/
namespace Fresh.ScriptConfig.Compare

def documents : List String :=
  ["", "\n", "# a=x\n", "a=0\r\n", " [x] \na=before\n", "[y]\na=first\n", "　[ 語 ]\n鍵 = 値\n"].flatMap fun a =>
  ["", "a=1", "a=one=two", "bad\n = x", "[x]\na=2", "[ ]\na=3", "[x]\n[y]\na= "].flatMap fun b =>
  ["", "\n#ignored=a\n", "\n[x]\na=last\n", "\r\n[語]\n鍵=🍎", "\n[y]\na=4\na=5"].map fun c =>
  a ++ b ++ c

def quote (s : String) := "\"" ++ ((s.replace "\r" "\\r").replace "\n" "\\n") ++ "\""

def check (expected : Bool) : IO Unit := do
  let queries := [("","a"), ("",""), ("x","a"), ("x",""), ("y","a"), ("語","鍵"), ("missing","a")]
  if expected then
    for doc in documents do
      for (s,k) in queries do
        match reference doc.toList s.toList k.toList with
        | none => IO.println "nil"
        | some v => IO.println ("just " ++ String.ofList v)
  else
    IO.println ("for source in [" ++ String.intercalate "," (documents.map quote) ++ "]:")
    IO.println "    my c = std::text::config::parse source"
    for (s,k) in queries do
      IO.println ("    say (c.get " ++ quote s ++ " " ++ quote k ++ ")")

end Fresh.ScriptConfig.Compare

def main (args : List String) := Fresh.ScriptConfig.Compare.check (args == ["--expected"])
