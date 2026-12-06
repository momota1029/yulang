import WindowLimit669
open Dots.I137.C669

def check (text : String) (b : Bool) : IO Unit :=
  if b then IO.println s!"PASS {text}" else throw (IO.userError text)

def main (args : List String) : IO Unit := do
  let [a] := args | throw (IO.userError "expected C661 fixture directory")
  let dir : System.FilePath := ⟨a⟩
  let nativeOriginal := (← IO.FS.readBinFile (dir/"entry.yu")).data.toList
  let originalComment := (← IO.FS.readBinFile (dir/"open-block-comment.yu")).data.toList
  check "synthetic clean and open-comment sources have the same terminal bytes and opposite model verdicts"
    (atTerminal cleanExample == atTerminal commentExample &&
      (fullCall cleanExample).isSome && (fullCall commentExample).isNone)
  check "same limitation holds for byte-pinned archived entry/open-comment originals"
    (atTerminal nativeOriginal == atTerminal originalComment &&
      (fullCall nativeOriginal).isSome && (fullCall originalComment).isNone)
  check "terminal-only decision gets one archived side wrong whether set to allow or reject"
    (([false,true]).all (fun b =>
       (windowVerdict (fun _ => b) nativeOriginal != (fullCall nativeOriginal).isSome) ||
       (windowVerdict (fun _ => b) originalComment != (fullCall originalComment).isSome)))
  check "equal file length and absolute byte coordinates still cannot reveal the incoming comment"
    ((localView paddedExample).isSome &&
      localView paddedExample == localView commentExample &&
      (fullCall paddedExample).isSome && (fullCall commentExample).isNone)
