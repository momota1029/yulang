import EscapeOwner667
open Dots.I137.C667.Quotes

def check (text : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ text) else throw (IO.userError text)

def main (paths : List String) : IO Unit := do
  check "semantic lone normal quote is retained, while opaque escape reads it"
    (escapeEntry .normal "\"z".toList == .missingBeforeClose &&
      (hop .normal "\\\"z".toList).read == ['\\','"'])
  check "semantic exact heredoc delimiter is retained rather than half consumed"
    (escapeEntry (.heredoc 3) "\"\"\"z".toList == .missingBeforeClose)
  check "semantic erroneous-width quote run consumes exactly one simple target"
    (escapeEntry (.heredoc 3) "\"\"\"\"z".toList == .simple '"' false)
  check "EOF missing differs from recovery frame that only reports EOF"
    (escapeEntry .normal [] == .missingAtEof && (hop .normal ['\\']).endKind == none)
  check "lookalike Unicode prefix does not consume a second scalar"
    (escapeEntry .normal "u｛123}".toList == .simple 'u' false)
  if paths.length != 1 then throw (IO.userError "one pinned escape fixture directory")
  let d : System.FilePath := ⟨paths.head!⟩
  let targets : List (String × EscapeDecision) := [
    ("unicode",.unicode),("lambda",.simple 'λ' false),("lf",.simple '\n' true),
    ("crlf",.simple '\r' false),("double-quote",.simple '"' false)]
  for (name,e) in targets do
    let b ← IO.FS.readBinFile (d / name)
    let some s := String.fromUTF8? b | throw (IO.userError "fixture UTF-8")
    check ("exact authored " ++ name ++ " literal gives the expected local escape entry")
      (s.toList.take 2 == ['"','\\'] && escapeEntry .normal (s.toList.drop 2) == e)
