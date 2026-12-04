import Yulang.GeneralDeclarativeI65I74SurfaceA2I119ChildBodyWire623
import Yulang.GeneralDeclarativeI65I74SurfaceA2I119CanonicalDecode623

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119

#print axioms C623Body.frozen_positive_has_counterexample
#print axioms C623Body.counter_file_has_exact_declared_wire623
#print axioms C623Body.exact_declared_wire_rejected623
#print axioms canonical_original_byte_ingress_holds623

def demand (ok : Bool) (msg : String) : IO Unit :=
  if ok then IO.println ("PASS " ++ msg) else throw (IO.userError msg)

def main (args : List String) : IO Unit := do
  let [original, altered] := args | throw (IO.userError "pass the C622 and C623 .yu paths")
  let a ← IO.FS.readBinFile original
  let b ← IO.FS.readBinFile altered
  demand (a.data == positiveBytes.data && b.data == C623Body.positiveBytes.data)
    "both disk files byte-for-byte equal the corresponding Lean inputs"
  demand (a.size == 883 && b.size == 887) "UTF-8 sizes 883 and 887"
  demand (checkOriginal a 15 exClaim exWire) "unmodified C622 input is accepted"
  demand (!(checkOriginal b 15 exClaim C623Body.exactCounterWire623))
    "altered input is rejected with its own recomputed exact wire"
  let w := C623Body.exactCounterWire623
  let origins := w.writes.map (fun r => (r.address,r.origin.lo,r.origin.hi))
  demand (origins == [(87,574,607),(107,608,645),(86,661,663)])
    "actual two where origins and parent origin: 87/107/86"
  demand ((w.grant.useSite.lo,w.grant.useSite.hi) == (868,876))
    "grant use is the new input's binder at bytes [868,876)"
