import CoarseProbe668
open Dots.I137.C668 Dots.I137.C666 Dots.I137.C667.Mask
open I137Observer662 (Recovery PhysicalTouch Interferes)

def check (text : String) (ok : Bool) : IO Unit :=
  if ok then IO.println ("PASS " ++ text) else throw (IO.userError text)

def old (lo : Nat) (r : Recovery) : Bool :=
  lo ≤ r.extent.lo || lo < r.extent.hi

def main (args : List String) : IO Unit := do
  if args.length ≠ 2 then throw (IO.userError "exact quoted fixture and archived control directory")
  let d : System.FilePath := ⟨args[1]!⟩
  let bad ← IO.FS.readBinFile (d / "reserved-argument.yu")
  let raw := bad.data.toList
  let some p := tapePlan raw | throw (IO.userError "reserved physical geometry")
  let w : I137Observer662.Span := ⟨p.window.lo,p.window.hi⟩
  let c : Recovery := ⟨none,⟨1192,1192⟩⟩
  let e : Recovery := ⟨some 99,⟨1196,1196⟩⟩
  check "the two historically reported Missing positions pass both physical filters"
    (old w.lo c && old w.lo e && decide (PhysicalTouch w c.extent) &&
      decide (PhysicalTouch w e.extent))
  let late : Recovery := ⟨none,⟨w.hi,w.hi+1⟩⟩
  check "a positive unowned recovery touching only the LF is included by suffix but not by window"
    (old w.lo late && !decide (Interferes w 21 late))
  let before : Recovery := ⟨some 1,⟨w.lo-2,w.lo-1⟩⟩
  check "disjoint earlier recovery of same root owner is deliberately stricter in the new guard"
    (!old w.lo before && decide (Interferes w 1 before))
  let edge : Recovery := ⟨none,⟨w.hi,w.hi⟩⟩
  check "zero-width at the exact terminal end matters to both rules"
    (old w.lo edge && decide (PhysicalTouch w edge.extent))
  let trees := looseSplit
  check "two different model owners satisfy separate descendant flags but fail one-owner extraction"
    (oldLooksLike .field ⟨0,13⟩ trees && oldLooksLike .argument ⟨0,13⟩ trees &&
      (HeldRoot.checked trees (some []) ⟨0,13⟩).isNone)
  let all := List.range 13
  let agreements := all.all (fun lo => all.all (fun hi => all.all (fun a => all.all (fun b =>
    if a ≤ b ∧ b ≤ hi then
      let extent : I137Observer662.Span := ⟨a,b⟩
      old lo ⟨none,extent⟩ == decide (PhysicalTouch ⟨lo,hi⟩ extent)
    else true))))
  check "ordered bounded range equivalence survives finite exhaustive offset comparison"
    agreements
