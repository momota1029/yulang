import OwnerShape666
open Dots.I137.C666.OwnerShape

def ensure (msg : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ msg) else throw <| IO.userError msg

def w : Span := ⟨0,33⟩
def r : Span := ⟨8,16⟩
def f : Span := ⟨16,21⟩
def a : Span := ⟨22,33⟩
def neutral : Tree := .node .other w []
def receiverNode : Tree := .node .paren r [neutral]
def fieldNode : Tree := .node .field f []
def argumentNode (inner : Span) : Tree := .node .argument a [.node .chain a [.node .paren inner [neutral]]]
def body (nodes : List Tree) : Tree := .node .bindingBody w [.node .chain w nodes]
def owner (nodes : List Tree) : Tree := .node .other w nodes

def main : IO Unit := do
  let good := body [receiverNode,fieldNode,argumentNode a]
  ensure "one direct body with one complete chain returns the three exact windows"
    (inspect (owner [neutral,good]) w == some ⟨r,f,a⟩)
  ensure "two identical modeled bodies are not a singleton"
    (inspect (owner [good,good]) w == none)
  ensure "a body nested under an unrelated sibling is not a direct body"
    (inspect (owner [.node .other w [good]]) w == none)
  ensure "receiver and argument from one chain cannot borrow a field from the next"
    (inspect (owner [.node .bindingBody w [.node .chain w [receiverNode,argumentNode a],
      .node .chain w [fieldNode]]]) w == none)
  ensure "the inner grouped expression must have the exact outer argument span"
    (inspect (owner [body [receiverNode,fieldNode,argumentNode ⟨22,32⟩]]) w == none)
  ensure "a one-byte gap between receiver and field invalidates the chain window"
    (inspect (owner [body [receiverNode,.node .field ⟨17,21⟩ [],argumentNode a]]) w == none)
  ensure "a complete argument cannot end before the advertised final anchor"
    (inspect (owner [good]) ⟨0,34⟩ == none)
  ensure "two nested argument nodes do not masquerade as one contained chain"
    (inspect (owner [body [receiverNode,fieldNode,
      .node .argument a [.node .chain a [.node .paren a [],.node .paren a []]]]]) w == none)
