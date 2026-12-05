import LegacyAdapter659

open C659
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652

private def raw := include_str "../i134-c656/fixtures/ordinary-kept.yu"
private def child := include_str "../i134-c656/fixtures/ingress-public.yu"
private def q : OriginalOccurrence := ⟨"e.yu",15⟩
private def source (h : String) : List OriginalFile := [⟨"e.yu",raw.toUTF8⟩,⟨"h.yu",h.toUTF8⟩]
private def expect (s : String) (test : Bool) : IO Unit :=
  if test then IO.println ("PASS " ++ s) else throw (IO.userError s)

def main : IO Unit := do
  let files := source child
  let some [old] := writeReceipts files q | throw (IO.userError "missing legacy receipt")
  let some graph := importLegacyGraph files q [old] | throw (IO.userError "failed authorized upgrade")
  expect "legacy authenticated source upgrades to the independently checked physical graph"
    (checkReceipt files q old && checkGraph files q graph &&
      graph.receipts == [normalizeLegacyReceipt old])
  let some last := old.edges[5]? | throw (IO.userError "missing legacy covariance")
  let tampered := {old with edges := old.edges.take 5 ++ [{last with intoSite := old.head.headerSite}]}
  expect "a changed old packet that would normalize to the same correct graph is rejected before normalization"
    (normalizeLegacyReceipt tampered == normalizeLegacyReceipt old &&
      (importLegacyGraph files q [tampered]).isNone)
  let conflict := source (child.replace "{n: 'a}" "{n: 'r}")
  let some rawConflict := writeReceipts conflict q | throw (IO.userError "legacy shape not read")
  expect "legacy lexical success does not replace fresh row-versus-value kind validation"
    (rawConflict.length == 1 && (importLegacyGraph conflict q rawConflict).isNone)
  expect "an old packet or an empty packet cannot choose another original occurrence"
    ((importLegacyGraph files ⟨"e.yu",14⟩ [old]).isNone &&
      (importLegacyGraph files ⟨"e.yu",14⟩ []).isNone)
