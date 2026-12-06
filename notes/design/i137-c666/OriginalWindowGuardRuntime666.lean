import OriginalWindowGuard666
open Dots.I137.C666.OriginalWindowGuard Dots.I137.C666.HeldRoot Dots.I137.C666.OwnerShape

def ensure (msg : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ msg) else throw <| IO.userError msg

def w : Span := ⟨0,33⟩
def r : Span := ⟨8,16⟩
def f : Span := ⟨16,21⟩
def a : Span := ⟨22,33⟩
def tree : Tree := .node .other w [.node .bindingBody w [.node .chain w [
  .node .paren r [], .node .field f [], .node .argument a [.node .chain a [.node .paren a []]]
]]]
def raw (c : Char) (tail : String := "\n") : List UInt8 :=
  (String.ofList (List.replicate 33 c) ++ tail).toUTF8.data.toList

def reference : Observation := ⟨"entry.yu",raw 'x',[.token,.node true tree],some []⟩

def main : IO Unit := do
  ensure "exact original and known supplied complete observation are admitted"
    (inspectOriginal "entry.yu" (raw 'x') reference == some ⟨r,f,a⟩)
  ensure "same-length mutation cannot reuse the old stored source bytes"
    (inspectOriginal "entry.yu" (raw 'y') reference == none)
  ensure "same raw bytes cannot make a differently named source receipt match"
    (inspectOriginal "shadow.yu" (raw 'x') reference == none)
  let cr := raw 'x' "\r\n"
  ensure "authentic matching CRLF bytes do not license reuse of an LF endpoint"
    (inspectOriginal "entry.yu" cr {reference with sourceBytes := cr} == none)
  let noLF := raw 'x' ""
  ensure "an exact original without final LF is not a fixture of this comparator"
    (inspectOriginal "entry.yu" noLF {reference with sourceBytes := noLF} == none)
  ensure "exact origin cannot turn an unavailable recovery projection into a clean one"
    (inspectOriginal "entry.yu" (raw 'x') {reference with recovery := none} == none)
  ensure "right-edge zero-width recovery remains incoherent with a clean observation"
    (inspectOriginal "entry.yu" (raw 'x')
      {reference with recovery := some [⟨none,⟨33,33⟩⟩]} == none)
  ensure "agreeing copies deliberately do not attest the synthetic tree is real"
    (inspectOriginal "entry.yu" (raw 'y') {reference with sourceBytes := raw 'y'} == some ⟨r,f,a⟩)
