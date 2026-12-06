import CompareTransport664
open I137Observer662 I137Observer662.C664

def check (tag : String) (yes : Bool) : IO Unit :=
  if yes then IO.println ("PASS " ++ tag) else throw <| IO.userError tag

def target : Span := ⟨100, 120⟩
def trio : Three := ⟨⟨101,105⟩,⟨105,111⟩,⟨112,119⟩⟩
def soleBinding (innerArg : Span) : Binding :=
  ⟨7, target.lo, [
    .branch .chain ⟨101,119⟩ [
      .branch .parens trio.recv [],
      .branch .field trio.field [],
      .branch .mlargument trio.arg [
        .branch .chain trio.arg [.branch .parens innerArg []]]]]⟩

def main : IO Unit := do
  let b := soleBinding trio.arg
  let foreign : Recovery := ⟨some 8,⟨0,1⟩⟩
  let rs := some [foreign,⟨some 9,⟨1,2⟩⟩]
  let d := 3
  let f := fun n => if n == 7 then 100 else 200
  let b' := shiftBinding d f b
  let rs' := rs.map (List.map (relabel f d))
  let g := fun _ : Nat => 100
  check "original positive observer comparison" (compare target [b] rs trio)
  check "coherent observer translation with only target fibre injective"
    (f 8 == f 9 && compare (slide d target) [b'] rs' (shiftWanted d trio))
  check "translated wanted extents cannot validate stale descendant extents"
    (!compare (slide d target) [{ b' with body := b.body }] rs' (shiftWanted d trio))
  check "duplicate anchor remains rejected even when both shapes agree"
    (!compare target [b,b] rs trio &&
     !compare (slide d target) [b',b'] rs' (shiftWanted d trio))
  check "collapsed root fibre invalidates previously safe out-of-window recovery"
    (!compare (slide d target) [shiftBinding d g b]
       (rs.map (List.map (relabel g d))) (shiftWanted d trio))
  check "a wrong nested argument extent cannot borrow the outer extent"
    (!compare target [soleBinding ⟨113,119⟩] rs trio)
  check "unavailable recovery projection stays rejected, not empty"
    (!compare target [b] none trio && compare target [b] (some []) trio)
  check "unknown-owner point recovery on final byte boundary still rejects"
    (!compare target [b] (some [⟨none,⟨target.hi,target.hi⟩⟩]) trio)
