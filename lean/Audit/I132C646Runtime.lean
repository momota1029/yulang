import Yulang.GeneralDeclarativeI65I74SurfaceA2I132Compatibility646
import Audit.I132C646Authored

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open I125Upper643

def bytesControl646 (stem : String) : IO ByteArray := do
  let p : System.FilePath := "../notes/design/i130-c645/fixtures/" ++ stem ++ ".yu"
  if ← p.pathExists then IO.FS.readBinFile p
  else IO.FS.readBinFile ("../notes/design/i125-c643/fixtures/" ++ stem ++ ".yu")

def require646 (ok : Bool) (why : String) : IO Unit :=
  unless ok do throw (IO.userError why)

def checkToken646 (bs : ByteArray) (w : WrittenToken645) : Bool :=
  tokenBytes645 bs w

theorem apply_fixed646 (bs : ByteArray) (q : Nat) (r : MethodReport645) (w : MethodWire646)
    (ok : checkKnown646 bs q r w = true) :
    ∃ src, SourceWritten645 bs q src ∧ AnswerWritten646 bs q src r w ∧
      ∃ c v, AnswerWritten646 bs q src c v ∧ checkKnown646 bs q c v = true := by
  obtain ⟨src,hs,ha⟩ := (scoped_known_original_role_holds646 bs q).2 r w ok
  exact ⟨src,hs,ha,(scoped_known_original_role_holds646 bs q).1 src hs⟩

def verify646 (bs : ByteArray) (q : Nat) (r : MethodReport645) (w : MethodWire646) : IO Unit :=
  if h : checkKnown646 bs q r w = true then
    let _proof := apply_fixed646 bs q r w h
    pure ()
  else throw (IO.userError "the frozen checker rejects the actual claims")

def expectedAnchor646 (s anchor spell : String) : IO Site := do
  let [before,_] := s.splitOn (anchor ++ spell)
    | throw (IO.userError s!"expected a unique literal anchor: {anchor ++ spell}")
  let lo := before.utf8ByteSize + anchor.utf8ByteSize
  return ⟨lo,lo + spell.utf8ByteSize⟩

def showSite646 (s : Site) : String := s!"[{s.lo},{s.hi})"

def testOrigin646 (stem ty body : String) (typeDefault bodyDefault : Bool) (seat : Nat := 12) : IO Unit := do
  let bs ← IO.FS.readBinFile ("../notes/design/i132-c646/fixtures/" ++ stem ++ ".yu")
  let some s := String.fromUTF8? bs | throw (IO.userError "invalid UTF-8 fixture")
  let typeStart := if typeDefault then "role RightLabel 'x:\n    type note = " else
    "impl RightLabel seed:\n    type note = "
  let bodyStart := if bodyDefault then "    our x.right_label: () -> str\n    our x.right_label u = " else
    if typeDefault then "impl RightLabel seed:\n    our x.right_label u = " else
      "impl RightLabel seed:\n    type note = " ++ ty ++ "\n    our x.right_label u = "
  let expTy ← expectedAnchor646 s typeStart ty
  let expBody ← expectedAnchor646 s bodyStart body
  let expLT ← expectedAnchor646 s "impl LeftLabel seed:\n    type out = " "rose"
  let expLB ← expectedAnchor646 s "impl LeftLabel seed:\n    type out = rose\n    our x.left_label u = "
    (if stem == "role-shift-before" then "\"左の前置きが長い🐾\"" else "\"明示左\"")
  let some (.role c,.role w l r) := runKnown646 bs 16 | throw (IO.userError s!"role missing in {stem}")
  let some (.role oldC,.role old) := runKnown645 bs 16 | throw (IO.userError "old role fixture did not replay")
  require646 (c == oldC && c.election == some (.kept seat)) "election changed"
  require646 ([l.ty,l.body,r.ty,r.body].all (checkToken646 bs) &&
    l.ty.site == expLT && l.body.site == expLB && r.ty.site == expTy && r.body.site == expBody &&
    r.ty.spelling == ty && r.body.spelling == body && r.ty.isDefault == typeDefault &&
    r.body.isDefault == bodyDefault && !l.ty.isDefault && !l.body.isDefault)
    "one of four role spans disagrees with the independent UTF-8 anchor"
  require646 (w == publicRole646 old l r && w.release.right.ty.origin.site == expTy &&
    w.release.right.body.origin.site == expBody && w.argumentRead == old.argumentRead &&
    w.freshGraph == old.freshGraph && w.inputs == old.inputs && w.visits == old.visits &&
    w.bodies == old.bodies && w.projectionPhase == old.projectionPhase)
    "public role actual wire or physical phase changed incorrectly"
  verify646 bs 16 (.role c) (.role w l r)
  let ot := old.release.right.ty.origin.site
  let ob := old.release.right.body.origin.site
  if stem == "role-late-default-holder" then
    require646 (bs.data == lateRoleFile646.emit.toUTF8.data) "audit bytes differ from independent authored witness"
    let _bothDirections := late_role_both_ways646
    require646 (ot == ⟨800,805⟩ && ob == ⟨865,876⟩ && expTy == ⟨797,802⟩ &&
      expBody == ⟨862,873⟩ && (String.fromUTF8? (bs.extract ob.lo ob.hi)).isNone)
      "did not reproduce old invalid UTF-8 source slice"
  let shadowTy := {r with ty := {r.ty with site := ot}}
  let shadowBody := {r with body := {r.body with site := ob}}
  let shadowBoth := {shadowTy with body := shadowBody.body}
  for forged in [shadowTy, shadowBody, shadowBoth] do
    if forged != r then
      require646 (!(checkKnown646 bs 16 (.role c) (.role w l forged)) &&
        !(checkKnown646 bs 16 (.role c) (.role (publicRole646 w l forged) l r)) &&
        !(checkKnown646 bs 16 (.role c) (.role (publicRole646 w l forged) l forged)))
        "accepted an old type, body or both coordinates"
  for forged in [{r with ty := {r.ty with row := r.ty.row + 1}},
    {r with body := {r.body with row := r.body.row + 1}},
    {r with ty := {r.ty with isDefault := !r.ty.isDefault}},
    {r with body := {r.body with isDefault := !r.body.isDefault}},
    {r with ty := {r.ty with spelling := r.ty.spelling ++ "x"}},
    {r with body := {r.body with spelling := r.body.spelling ++ "x"}}] do
    require646 (!(checkKnown646 bs 16 (.role c) (.role (publicRole646 w l forged) l forged)))
      "accepted false declaration, default, or spelling evidence"
  require646 (!(checkKnown646 bs 15 (.role c) (.role w l r))) "wrong occurrence accepted"
  IO.println s!"PASS {stem}: role kept {seat}; type {showSite646 ot} -> {showSite646 expTy}, body {showSite646 ob} -> {showSite646 expBody}; exact original wire and mutations"

def conservative646 (stem : String) (q : Nat) : IO Unit := do
  let bytes ← bytesControl646 stem
  match runKnown645 bytes q,runKnown646 bytes q with
  | none,none => pure ()
  | some (r,.upper w o), some (s,.upper v p) =>
    require646 (r == s && w == v && o == p) "upper claims changed"
    verify646 bytes q s (.upper v p)
  | some (r,.noConsumerWire), some (s,.noConsumerWire) =>
    require646 (r == s) "ambiguity changed"
    verify646 bytes q s .noConsumerWire
  | some (r,.role w), some (s,.role v l p) =>
    require646 (r == s && v == publicRole646 w l p && [l.ty,l.body,p.ty,p.body].all (checkToken646 bytes))
      "role classification, physical wire or original token changed unexpectedly"
    verify646 bytes q s (.role v l p)
  | _,_ => throw (IO.userError s!"old vs new route or acceptance differs: {stem}")
  IO.println s!"PASS unchanged classification {stem}"

def main : IO Unit := do
  testOrigin646 "role-late-default-holder" "azure" "\"既定右\"" true true
  testOrigin646 "role-long-default" "sapphire_long" "\"既定𠮷—café🐾\"" true true
  testOrigin646 "role-shift-before" "azure" "\"既定右\"" true true
  testOrigin646 "role-explicit-type" "azure" "\"既定右\"" false true
  testOrigin646 "role-explicit-body" "azure" "\"明示の右🐾\"" true false
  testOrigin646 "role-late-explicit-child" "azure" "\"遅い明示𝄞\"" false false 11
  for (stem,q) in [("upper-field-wins",16),("upper-field-skips-role-root-k2",16),
      ("upper-companion-wins",17),("companion-field-and-method-share-name",17),
      ("upper-field-wins-late-default-holder",16),("upper-companion-wins-late-default-holder",17),
      ("one-impl-two-role-names",16),("one-role-k2-other-role-safe",17),
      ("same-role-k2-reordered",17),("two-roles-both-safe",17),("two-roles-both-safe-reordered",17),
      ("role-no-applicable-impl",16),("upper-unrelated-visible-impl",17),
      ("companion-requested-member-missing",17),("upper-alien-owner",17),
      ("upper-private-companion",17),("upper-wrong-constructor-tag",17),
      ("upper-duplicate-nominal-owner",19),("old-field-not-callable",16)] do
    conservative646 stem q
