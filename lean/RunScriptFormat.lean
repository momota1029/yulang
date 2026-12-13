import Fresh.ScriptFormat

/-! Emit either a script or its expected stdout. Inputs include multibyte
    fill characters, unequal halves of center padding and empty bodies. -/
namespace Fresh.ScriptFormat.Compare

def alignment : List (String × Align × Option Char) :=
  [("",.right,none), ("<",.left,none), ("🍎^",.center,some '🍎'), ("*>",.right,some '*')]

def parts : List (String × Kind × String × String) :=
  [("x",.lower,"255","ff"), ("X",.upper,"255","FF"),
   ("?",.debug,"word","\"あ🍓bc\""), ("",.display,"word","あ🍓bc"),
   ("",.display,"(-42)","-42")]

def check (expected : Bool) : IO Unit := do
  unless expected do IO.println "my word = \"あ🍓bc\""
  for (label,align,fill) in alignment do
    for (kindText,kind,value,body) in parts do
      for (flags,plus,alternate,zero) in
          [("",false,false,false), ("+#0",true,true,true), ("-#",false,true,false)] do
        for (digits,width) in [("",0),("7",7)] do
          for (suffix,precision) in [("",none),(".0",some 0),(".2",some 2)] do
            let spec : Spec := {kind,align,fill,zero,plus,alternate,width,precision}
            if expected then
              IO.println (String.ofList (reference spec body.toList))
            else
              let marker := label ++ flags ++ digits ++ suffix ++ kindText
              IO.println ("say \"%" ++ marker ++ "{" ++ value ++ "}\"")

end Fresh.ScriptFormat.Compare

def main (args : List String) := Fresh.ScriptFormat.Compare.check (args == ["--expected"])
