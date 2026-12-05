import Yulang.GeneralDeclarativeI65I74SurfaceA2I130Proof645

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open I125Upper643

private def require (label : String) (ok : Bool) : IO Unit :=
  unless ok do throw (IO.userError label)

private def fixture (dir name : String) : IO ByteArray :=
  IO.FS.readBinFile (dir ++ "/" ++ name ++ ".yu")

private def utf8 (bytes : ByteArray) : IO String :=
  match String.fromUTF8? bytes with
  | some text => pure text
  | none => throw (IO.userError "fixture is not UTF-8")

private def window (bytes : ByteArray) (site : Site) : Option String :=
  String.fromUTF8? (bytes.extract site.lo site.hi)

/-- Locate a token from a unique literal prefix in the raw fixture text. -/
private def spanAfter (text anchor token : String) : IO Site := do
  let [before, after] := text.splitOn anchor
    | throw (IO.userError s!"anchor must be unique: {repr anchor}")
  require s!"expected {repr token} after {repr anchor}" (after.startsWith token)
  let lo := before.utf8ByteSize + anchor.utf8ByteSize
  pure ⟨lo, lo + token.utf8ByteSize⟩

private def collision (dir : String) : IO Unit := do
  let bytes ← fixture dir "companion-field-and-method-share-name"
  let text ← utf8 bytes
  let field ← spanAfter text "struct upperbox { " "view"
  let meth ← spanAfter text "with:\n    our x." "view"
  let literal ← spanAfter text "(upperbox { " "view"
  let q := 17
  let some d := readUpperDoc bytes | throw (IO.userError "collision envelope failed")
  let some f := decodeTrial d.preludeOnlyText.toUTF8
    | throw (IO.userError "collision declarations failed to decode")
  require "same-name declarations must pass the static checks"
    (ownUpperMember d && nominalConstructionOK d f && checkStaticDecls f &&
      firstTierCollision645 d)
  let some internal := preflightUpper645 d q | throw (IO.userError "collision failed preflight")
  let some receipt := readOriginalRelease645 bytes d f internal
    | throw (IO.userError "collision producer did not produce valid origins")
  let some (.first oldReport, .first oldWire) := runKnown643 bytes q
    | throw (IO.userError "original C643 did not elect companion")
  require "old replay" (oldReport == .companion q "upperbox" meth &&
    checkKnown643 bytes q (.first oldReport) (.first oldWire))
  let report := MethodReport645.upperAmbiguous q field meth
  let fakeWire := MethodWire645.upper (publicUpper645 internal receipt) receipt
  require "expected precisely the call error and no consumer wire"
    (runKnown645 bytes q == some (report, .noConsumerWire) &&
      checkKnown645 bytes q report .noConsumerWire)
  require "swapped, literal, wrong occurrence, old winners or wire survived"
    (![checkKnown645 bytes q (.upperAmbiguous q meth field) .noConsumerWire,
       checkKnown645 bytes q (.upperAmbiguous q literal meth) .noConsumerWire,
       checkKnown645 bytes (q-1) report .noConsumerWire,
       checkKnown645 bytes q (.upper oldReport) (.upper oldWire receipt),
       checkKnown645 bytes q (.upper oldReport) fakeWire,
       checkKnown645 bytes q report fakeWire].any id)
  let distinct ← fixture dir "distinct-companion-field"
  require "only renaming the field and its constructor label should restore the winner"
    (match runKnown645 distinct q with
     | some (.upper (.companion _ owner _), .upper ..) => owner == "upperbox"
     | _ => false)
  IO.println s!"PASS original collision: q={q}, field [{field.lo},{field.hi}), method [{meth.lo},{meth.hi}); preflight accepts both declarations; only call ambiguity without wire"

private def moved (dir name : String) (q : Nat) (tyToken bodyToken leftBody : String)
    (companion : Bool) : IO Unit := do
  let bytes ← fixture dir name
  let text ← utf8 bytes
  let ty ← spanAfter text "role RightLabel 'x:\n    type note = " tyToken
  let body ← spanAfter text "our x.right_label u = " bodyToken
  let leftTy ← spanAfter text "impl LeftLabel seed:\n    type out = " "rose"
  let left ← spanAfter text "impl LeftLabel seed:\n    type out = rose\n    our x.left_label u = "
    leftBody
  let use ← spanAfter text "({n: loop " "prepared"
  let some (.first oldReport, .first old) := runKnown643 bytes q
    | throw (IO.userError s!"{name}: old replay did not accept")
  require s!"{name}: old pair rejected" (checkKnown643 bytes q (.first oldReport) (.first old))
  let some (.upper report, .upper w o) := runKnown645 bytes q
    | throw (IO.userError s!"{name}: new upper pair not returned")
  require s!"{name}: wrong tier" (match report with
    | .field .. => !companion
    | .companion .. => companion)
  require s!"{name}: exact replay" (checkKnown645 bytes q (.upper report) (.upper w o))
  for (receipt, site, spelling, isDefault) in
      [(o.left.ty, leftTy, "rose", false), (o.left.body, left, leftBody, false),
       (o.right.ty, ty, tyToken, true), (o.right.body, body, bodyToken, true)] do
    require s!"{name}: token {repr spelling} differs from independent original span"
      (receipt.site == site && receipt.spelling == spelling && receipt.isDefault == isDefault &&
       window bytes receipt.site == some spelling)
  require s!"{name}: wire and read must point to the same original bytes"
    (w.release.left.ty.origin.site == leftTy && w.release.left.body.origin.site == left &&
     w.release.right.ty.origin.site == ty && w.release.right.body.origin.site == body &&
     w.rawRead.grant.useSite == use && o.readUse == use && window bytes use == some "prepared")
  let shifted (site : Site) : Site :=
    ⟨site.lo + old.shiftedPrelude, site.hi + old.shiftedPrelude⟩
  let oldTy := shifted old.release.right.ty.origin.site
  let oldBody := shifted old.release.right.body.origin.site
  require s!"{name}: fixture failed to displace both sites" (oldTy != ty && oldBody != body)
  if name.endsWith "late-default-holder" then
    require s!"{name}: old body should reproduce invalid UTF-8" (window bytes oldBody == none)
  let forged := {o with right := {o.right with
      ty := {o.right.ty with site := oldTy}
      body := {o.right.body with site := oldBody}}}
  let wrongFlag := {o with right := {o.right with body := {o.right.body with isDefault := false}}}
  let wrongRow := {o with right := {o.right with ty := {o.right.ty with row := o.right.ty.row + 1}}}
  let wrongSpelling := {o with right := {o.right with body := {o.right.body with spelling := leftBody}}}
  let rightByte := {o with right := {o.right with body :=
    {o.right.body with site := ⟨body.lo + 1, body.hi⟩}}}
  let producerUse ← spanAfter text "my loop(n: rose) = {next: loop n}\n\nmy " "prepared"
  -- The spelling occurs more than once. Only the actual argument can own the grant.
  let wrongUse := {o with readUse := producerUse}
  for mutation in [forged, wrongFlag, wrongRow, rightByte, wrongUse] do
    require s!"{name}: altered receipt or rewired copy accepted"
      (!checkKnown645 bytes q (.upper report) (.upper w mutation) &&
       !checkKnown645 bytes q (.upper report) (.upper (publicUpper645 w mutation) o) &&
       !checkKnown645 bytes q (.upper report) (.upper (publicUpper645 w mutation) mutation))
  require s!"{name}: altered spelling accepted"
    (!checkKnown645 bytes q (.upper report) (.upper w wrongSpelling))
  require s!"{name}: wrong occurrence accepted"
    (!checkKnown645 bytes (q-1) (.upper report) (.upper w o))
  IO.println s!"PASS {name}: type [{oldTy.lo},{oldTy.hi}) → [{ty.lo},{ty.hi}) {repr tyToken}; body [{oldBody.lo},{oldBody.hi}) → [{body.lo},{body.hi}) {repr bodyToken}; read [{use.lo},{use.hi}); forged sites, flag, row, spelling and grant rejected"

private def fileScope (dir : String) : IO Unit := do
  let a ← fixture dir "upper-unrelated-visible-impl"
  let some d := readUpperDoc a | throw (IO.userError "unrelated fixture envelope failed")
  let some f := decodeTrial d.preludeOnlyText.toUTF8 | throw (IO.userError "unrelated prelude failed")
  require "unrelated fixture did not isolate all-binary-impl method guard"
    (ownUpperMember d && (List.range f.rows.length).all (checkStaticDeclAt f) &&
     !validMultiArities f && (runKnown645 a 17).isNone)
  let b ← fixture dir "companion-requested-member-missing"
  let some doc := readUpperDoc b | throw (IO.userError "missing member envelope failed")
  let some pre := decodeTrial doc.preludeOnlyText.toUTF8 | throw (IO.userError "missing member prelude failed")
  require "missing fixture did not isolate the unsupported fallback"
    (!ownUpperMember doc && checkStaticDecls pre && (decodeTrial b).isNone &&
     (runKnown645 b 17).isNone)
  IO.println "PASS original C643 scope fixtures: unrelated impl passes all local checks; missing upper member has no old-grammar route"

private def roleProvenance (dir : String) : IO Unit := do
  let bytes ← fixture dir "role-late-default-holder"
  let text ← utf8 bytes
  let ty ← spanAfter text "role RightLabel 'x:\n    type note = " "azure"
  let body ← spanAfter text "our x.right_label u = " "\"既定右\""
  let use ← spanAfter text ".view ({n: loop " "prepared"
  let some (.role report, .role wire) := runKnown645 bytes 16
    | throw (IO.userError "late default role control must be admitted")
  let shadowTy := wire.release.right.ty.origin.site
  let shadowBody := wire.release.right.body.origin.site
  require "role control did not reproduce the inherited shadow-coordinate release"
    (report.election == some (.kept 12) &&
     checkKnown645 bytes 16 (.role report) (.role wire) &&
     window bytes shadowTy != some "azure" && window bytes shadowBody == none &&
     shadowTy != ty && shadowBody != body &&
     wire.argumentRead.grant.useSite == use && window bytes use == some "prepared")
  let child := wire.release.right
  let corrected := {child with
    ty := {child.ty with origin := {child.ty.origin with site := ty}}
    body := {child.body with origin := {child.body.origin with site := body}}}
  let originalWire := {wire with release := {wire.release with right := corrected}}
  require "unchanged role checker unexpectedly accepted rebased origins"
    (!checkKnown645 bytes 16 (.role report) (.role originalWire))
  IO.println s!"OBSERVED role winner .kept 12: type [{shadowTy.lo},{shadowTy.hi}) vs original [{ty.lo},{ty.hi}); body [{shadowBody.lo},{shadowBody.hi}) is invalid UTF-8, original [{body.lo},{body.hi}); corrected wire rejected; read grant has original site"

/-- Replay the original C643 probes and independent C645 controls from a fixture directory. -/
def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected fixture directory")
  collision dir
  moved dir "upper-field-wins-late-default-holder" 16 "azure" "\"既定右\"" "\"明示左\"" false
  moved dir "upper-companion-wins-late-default-holder" 17 "azure" "\"既定右\"" "\"明示左\"" true
  moved dir "field-late-utf8-length" 16 "sapphire_long" "\"既定𠮷—café🐾\"" "\"左🪴\"" false
  moved dir "companion-late-utf8-length" 17 "cyanmedium" "\"右𝄞 とé\"" "\"明示左\"" true
  fileScope dir
  roleProvenance dir
