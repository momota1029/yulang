import UnicodeEscape667
open Dots.I137.C667.Quotes

def check (text : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ text) else throw (IO.userError text)

def read (s : String) : UnicodeLocal := unicodeBody .normal s.toList

def main (paths : List String) : IO Unit := do
  check "non-ASCII fullwidth digit is malformed, not a hex token"
    (read "５}\"" == ⟨[],"５".toList,['}'],"\"".toList,false,false⟩)
  check "malformed heredoc run of the wrong quote width cannot advance past caller closing width"
    (unicodeBody (.heredoc 3) "g\"\"\"\"\n\"\"\"tail".toList ==
      ⟨[],"g\"\"\"\"\n".toList,[],"\"\"\"tail".toList,false,true⟩)
  if paths.length != 1 then throw (IO.userError "one pinned Unicode fixture directory")
  let d : System.FilePath := ⟨paths.head!⟩
  let tab : List (String × String × String × String × String × Bool × Bool) := [
    ("valid","1aF","","}","\"tail",false,false),("empty","","","}","\"tail",true,false),
    ("malformed","","g!","}","\"tail",false,false),
    ("q0","","","","\"tail",true,true),("q1","1","","","\"tail",false,true),
    ("p0","","","","%fmt",true,true),("p1","1","","","%fmt",false,true),
    ("qbad","","g","","\"tail",false,true),("pbad","","g","","%fmt",false,true),
    ("e0","","","","",true,true),("e1","1","","","",false,true),("ebad","","g","","",false,true)]
  for (name,h,b,c,r,mh,mc) in tab do
    let bytes ← IO.FS.readBinFile (d / name)
    let some source := String.fromUTF8? bytes | throw (IO.userError "checked UTF-8 source")
    check ("local escape plan on exact authored case " ++ name)
      (source.toList.take 4 == ['"','\\','u','{'] &&
        unicodeBody .normal (source.toList.drop 4) ==
          ⟨h.toList,b.toList,c.toList,r.toList,mh,mc⟩)
