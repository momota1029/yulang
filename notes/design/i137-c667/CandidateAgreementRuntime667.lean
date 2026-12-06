import CandidateAgreement667
open Dots.I137.C667.Mask Dots.I137.C666

def check (text : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ text) else throw (IO.userError text)

def bytes (s : String) : List UInt8 := s.toUTF8.data.toList
def raw := bytes "x (r).f (a)\n"
def w : Range := ⟨0,11⟩
def t : Three := ⟨⟨2,5⟩,⟨5,7⟩,⟨8,11⟩⟩

def tree (correct : Bool) : OwnerShape.Tree :=
  let window : OwnerShape.Span := ⟨0,11⟩
  let field : OwnerShape.Span := if correct then ⟨5,7⟩ else ⟨5,6⟩
  .node .other window [.node .bindingBody window [.node .chain window [
    .node .paren ⟨2,5⟩ [], .node .field field [],
    .node .argument ⟨8,11⟩ [.node .chain ⟨8,11⟩ [.node .paren ⟨8,11⟩ []]]
  ]]]

def ref : OriginalWindowGuard.Observation := ⟨"sample.yu",raw,[.token,.node true (tree true)],some []⟩

def main : IO Unit := do
  check "matching synthetic source envelope and supplied observation agree"
    (checkAgreement "sample.yu" raw w 2 4 [] ref == some t)
  check "an independently wrong held field extent is not repaired by the raw oracle"
    (checkAgreement "sample.yu" raw w 2 4 []
      { ref with entries := [.token,.node true (tree false)] } == none)
  check "unknown recovery is not allowed to count as clean despite all three ranges"
    (checkAgreement "sample.yu" raw w 2 4 []
      { ref with recovery := none } == none)
  check "same-owner recovery elsewhere still blocks the agreement"
    (checkAgreement "sample.yu" raw w 2 4 []
      { ref with recovery := some [⟨some 0,⟨300,301⟩⟩] } == none)
  check "a nonempty unrelated range wholly after the right edge is disjoint"
    (checkAgreement "sample.yu" raw w 2 4 []
      { ref with recovery := some [⟨none,⟨12,13⟩⟩] } == some t)
  check "same original bytes cannot repoint the observation to another file path"
    (checkAgreement "different.yu" raw w 2 4 [] ref == none)
  check "same-length byte edit cannot be hidden by matching ranges"
    (checkAgreement "sample.yu" (bytes "x (r).g (a)\n") w 2 4 [] ref == none)
  check "caller cannot substitute a different terminal window with the same extent end"
    (checkAgreement "sample.yu" raw ⟨1,11⟩ 2 4 [] ref == none)
  check "a raw candidate in an owned zone cannot be promoted by matching held windows"
    (checkAgreement "sample.yu" raw w 2 4 [⟨4,6⟩] ref == none)
  check "a duplicate marked direct root is rejected instead of picking the right-looking one"
    (checkAgreement "sample.yu" raw w 2 4 []
      { ref with entries := [.node true (tree true),.node true (tree true)] } == none)
