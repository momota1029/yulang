import Yulang.GeneralDeclarativeI65I74SurfaceA2I122Examples628

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I122

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I122.Fixtures

def must628 (test : String) (ok : Bool) : IO Unit := do
  if !ok then throw (IO.userError test)
  IO.println ("PASS " ++ test)

def main (args : List String) : IO Unit := do
  let [p0,p1,p2,p3] := args | throw (IO.userError "expected four .yu paths")
  let b0 ← IO.FS.readBinFile p0
  let b1 ← IO.FS.readBinFile p1
  let b2 ← IO.FS.readBinFile p2
  let b3 ← IO.FS.readBinFile p3
  must628 "default-bytes-match-Lean-premises" (b0.data == defaultText.toUTF8.data && b0.size == 556)
  must628 "explicit-bytes-match-Lean-premises" (b1.data == explicitText.toUTF8.data && b1.size == 608)
  must628 "missing-member-bytes-match-Lean-counterexample" (b2.data == missingText.toUTF8.data && b2.size == 559)
  must628 "mismatched-body-bytes-match-Lean-counterexample" (b3.data == mismatchText.toUTF8.data && b3.size == 612)
  let some f0 := decode b0 | throw (IO.userError "decode default failed")
  let some f1 := decode b1 | throw (IO.userError "decode explicit failed")
  let some f2 := decode b2 | throw (IO.userError "decode undeclared projection failed")
  let some f3 := decode b3 | throw (IO.userError "decode type mismatch failed")
  let some (c,w) := realize f0 f0.consumerAt | throw (IO.userError "actual defaults failed")
  let some (c',w') := realize f1 f1.consumerAt | throw (IO.userError "explicit member failed")
  must628 "both-real-default-members" (checkOriginal b0 f0.consumerAt c w &&
    w.typeChoice.origin.isDefault && w.methodChoice.origin.isDefault && w.typeChoice.nominal == "rose")
  must628 "both-real-explicit-members-win" (checkOriginal b1 f1.consumerAt c' w' &&
    !w'.typeChoice.origin.isDefault && !w'.methodChoice.origin.isDefault && w'.typeChoice.nominal == "amber")
  must628 "same-election-through-default-and-explicit"
    (decide (c.child = c'.child ∧ c.parent = c'.parent ∧ c.next = c'.next))
  must628 "real-source-projection-byte-site"
    ((b0.extract w.reservation.component.writtenRhs.lo w.reservation.component.writtenRhs.hi).data ==
      ("list 'a::item".toUTF8).data)
  must628 "real-source-holder-where-site"
    ((b0.extract w.reservation.component.whereSite.lo w.reservation.component.whereSite.hi).data ==
      ("    where 'a: Container".toUTF8).data)
  must628 "real-default-type-spelling"
    ((b0.extract w.typeChoice.origin.site.lo w.typeChoice.origin.site.hi).data == ("rose".toUTF8).data)
  must628 "real-explicit-type-spelling"
    ((b1.extract w'.typeChoice.origin.site.lo w'.typeChoice.origin.site.hi).data == ("amber".toUTF8).data)
  must628 "utf8-default-method-body"
    ((b0.extract w.methodChoice.origin.site.lo w.methodChoice.origin.site.hi).data == ("\"既定\"".toUTF8).data)
  must628 "utf8-explicit-method-body"
    ((b1.extract w'.methodChoice.origin.site.lo w'.methodChoice.origin.site.hi).data == ("\"明示\"".toUTF8).data)
  must628 "uses-written-release-binding"
    ((b0.extract w.grant.useSite.lo w.grant.useSite.hi).data == ("prepared".toUTF8).data)
  must628 "unwritten-associated-member-refused" (realize f2 f2.consumerAt).isNone
  must628 "explicit-body-type-mismatch-refused" (realize f3 f3.consumerAt).isNone
  let wrongOwner := { w.reservation.component with roleRow := w.reservation.component.roleRow + 1 }
  must628 "wrong-reserved-holder-refused"
    (!checkOriginal b0 f0.consumerAt c {w with reservation := {w.reservation with component := wrongOwner}})
  let wrongSite := {w.reservation.component with writtenRhs := ⟨0,1⟩}
  must628 "wrong-reserved-span-refused"
    (!checkOriginal b0 f0.consumerAt c {w with reservation := {w.reservation with component := wrongSite}})
  let wrongWrite := w.writes.map (fun row => {row with site := ⟨0,1⟩})
  must628 "wrong-write-span-refused" (!checkOriginal b0 f0.consumerAt c {w with writes := wrongWrite})
  let wrongAddr := w.writes.map (fun row => {row with address := row.address + 1})
  must628 "wrong-write-address-refused" (!checkOriginal b0 f0.consumerAt c {w with writes := wrongAddr})
  must628 "forged-default-type-refused"
    (!checkOriginal b1 f1.consumerAt c' {w' with typeChoice := w.typeChoice})
  must628 "forged-default-method-refused"
    (!checkOriginal b1 f1.consumerAt c' {w' with methodChoice := w.methodChoice})
  must628 "stale-grant-refused"
    (!checkOriginal b0 f0.consumerAt c {w with grant := {w.grant with phase := 0}})
  must628 "directed-bound-not-equality"
    (!checkOriginal b0 f0.consumerAt c {w with holdingEq := {w.holdingEq with kind := .lower}})
  let rival : ImplDecl := ⟨"Container",.named "seed",none,
      some ("item",.named "amber"),some ("mark",.literal "rival")⟩
  let two : Document := {f0 with decls := f0.decls ++ [.implementation rival]}
  let some originalTwo := decode two.emit.toUTF8 | throw (IO.userError "rival source round-trip")
  let hits := (tape originalTwo (.child "Container" "seed")).filter (·.hit)
  must628 "same-input-different-output-stays-ambiguous"
    (hits.length == 2 && (realize originalTwo originalTwo.consumerAt).isNone)
  IO.println (repr (w.reservation,w.writes,w.grant,w.typeChoice,w.methodChoice))
  IO.println (repr (w'.reservation,w'.writes,w'.grant,w'.typeChoice,w'.methodChoice))
