import RootSelection666
open Dots.I137.C666.RootOrdinal

def ensure (msg : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ msg) else throw <| IO.userError msg

def main : IO Unit := do
  let t : RootChild := .token
  let u : RootChild := .node false
  let m : RootChild := .node true
  ensure "empty root has no marked candidate" (select [] == none)
  ensure "unmarked raw tokens and unmarked nodes cannot select" (select [t,u,t] == none)
  ensure "a single marked node at the first raw position selects rank zero"
    (select [m,t] == some (0,0))
  ensure "unmarked nodes advance the ordinal while tokens only advance raw index"
    (select [t,u,t,m,t] == some (3,1))
  ensure "two equal marker flags at distinct raw nodes are not collapsed"
    (hits [m,t,u,m] == [(0,0),(3,2)] && select [m,t,u,m] == none)
  ensure "before filtering a second unmarked direct node still contributes rank"
    (select [u,t,u,t,m] == some (4,2))
  ensure "with a prefixed token the unique rank is the same and the raw site shifts"
    (select [u,m] == some (1,1) && select [t,u,m] == some (2,1))
  ensure "equal local ranks in different roots are not identifying data"
    (select [m,u] == some (0,0) && select [t,m,u] == some (1,0))
