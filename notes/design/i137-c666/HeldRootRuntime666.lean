import HeldRoot666
open Dots.I137.C666.HeldRoot Dots.I137.C666.OwnerShape

def ensure (msg : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ msg) else throw <| IO.userError msg

def w : Span := ⟨0,33⟩
def r : Span := ⟨8,16⟩
def f : Span := ⟨16,21⟩
def a : Span := ⟨22,33⟩
def empty : Tree := .node .other w []
def tree : Tree := .node .other w [.node .bindingBody w [.node .chain w [
  .node .paren r [], .node .field f [], .node .argument a [.node .chain a [.node .paren a []]]
]]]
def badShape : Tree := .node .other w [.node .bindingBody w [.node .chain w [
  .node .paren r [], .node .field f [], .node .argument a []
]]]
def root : List Entry := [.token,.node false empty,.token,.node true tree]

def main : IO Unit := do
  ensure "known clean observation with raw index three and node rank one is admitted"
    (checked root (some []) w == some ⟨r,f,a⟩)
  ensure "missing recovery projection does not impersonate an empty known list"
    (checked root none w == none)
  ensure "far recovery with the same node-only rank still interferes"
    (checked root (some [⟨some 1,⟨100,101⟩⟩]) w == none)
  ensure "far recovery labeled by the raw index is unrelated to rank one"
    (checked root (some [⟨some 3,⟨100,101⟩⟩]) w == some ⟨r,f,a⟩)
  ensure "a zero-width unknown-owner recovery at the argument endpoint interferes"
    (checked root (some [⟨none,⟨33,33⟩⟩]) w == none)
  ensure "positive-width other-owner recovery adjacent to the endpoint is disjoint"
    (checked root (some [⟨some 0,⟨33,34⟩⟩]) w == some ⟨r,f,a⟩)
  ensure "two marked owners cannot trade parts or pick one arbitrarily"
    (checked (root ++ [.node true tree]) (some []) w == none)
  ensure "unique owner and known clean recovery do not compensate for missing argument shape"
    (checked [.token,.node true badShape] (some []) w == none)
