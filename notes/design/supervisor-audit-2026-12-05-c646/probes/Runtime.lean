import Yulang.GeneralDeclarativeI65I74SurfaceA2I132Compatibility646
import Audit.I132C646Authored

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open I125Upper643

private def ensure (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def display (s : Site) : String := s!"[{s.lo},{s.hi})"

private structure OriginExpectation where
  row : Nat
  header : String
  lineStart : String
  spelling : String
  defaulted : Bool

-- Locate the declaration and line directly in the raw file, then count UTF-8
-- bytes. The line prefix includes the whole assignment up to the token.
private def locate (text : String) (want : OriginExpectation) : IO WrittenToken645 := do
  let blocks := text.splitOn "\n\n"
  let some block := blocks[want.row]? | throw (IO.userError "missing expected declaration row")
  ensure ((block.splitOn "\n").head? == some want.header) s!"wrong declaration at row {want.row}"
  let [before, after] := ("\n" ++ block).splitOn ("\n" ++ want.lineStart)
    | throw (IO.userError s!"missing or duplicate token line in {want.header}")
  ensure ((after.splitOn "\n").head? == some want.spelling) s!"wrong token in {want.header}"
  let earlier := ((blocks.take want.row).map (· ++ "\n\n")).foldl
    (fun n str => n + str.utf8ByteSize) 0
  let start := earlier + before.utf8ByteSize + want.lineStart.utf8ByteSize
  return ⟨want.row, ⟨start,start + want.spelling.utf8ByteSize⟩, want.spelling, want.defaulted⟩

private abbrev Claims := WrittenLeaf645 × WrittenLeaf645

private def oldOrigins (w : Wire635) : List I122.Origin :=
  [w.release.left.ty.origin, w.release.left.body.origin,
   w.release.right.ty.origin, w.release.right.body.origin]

private def tokens (claims : Claims) : List WrittenToken645 :=
  [claims.1.ty, claims.1.body, claims.2.ty, claims.2.body]

private def patchChild (child : GroundChild) (ty body : I122.Origin) : GroundChild :=
  {child with ty := {child.ty with origin := ty}, body := {child.body with origin := body}}

private def patchWire (w : Wire635) (origins : List I122.Origin) : IO Wire635 := do
  let [lt, lb, rt, rb] := origins | throw (IO.userError "expected four origins")
  return {w with release := {w.release with
    left := patchChild w.release.left lt lb, right := patchChild w.release.right rt rb}}

private def asOrigin (o : WrittenToken645) : I122.Origin :=
  ⟨o.row,o.site,o.isDefault⟩

private def patchClaim (claims : Claims) (i : Nat) (t : WrittenToken645) : Claims :=
  match i with
  | 0 => ({claims.1 with ty := t}, claims.2)
  | 1 => ({claims.1 with body := t}, claims.2)
  | 2 => (claims.1, {claims.2 with ty := t})
  | _ => (claims.1, {claims.2 with body := t})

private def rejects (bs : ByteArray) (q : Nat) (r : MethodReport645) (w : Wire635)
    (honest forged : Claims) : IO Unit := do
  let changed ← patchWire w ((tokens forged).map asOrigin)
  ensure (!(checkKnown646 bs q r (.role w forged.1 forged.2))) "accepted fabricated receipt"
  if changed != w then
    ensure (!(checkKnown646 bs q r (.role changed honest.1 honest.2))) "accepted fabricated wire"
    ensure (!(checkKnown646 bs q r (.role changed forged.1 forged.2))) "accepted matching fabrications"

private def roleCase (label : String) (bs : ByteArray) (picked : Nat)
    (expectations : List OriginExpectation) (decoys : List (Nat × OriginExpectation)) : IO Unit := do
  let q := 16
  let some text := String.fromUTF8? bs | throw (IO.userError "fixture is malformed UTF-8")
  let some (.role oldReport,.role old) := runKnown645 bs q
    | throw (IO.userError s!"missing old role report for {label}")
  let some (.role report,.role w l r) := runKnown646 bs q
    | throw (IO.userError s!"missing repaired role report for {label}")
  let some f := decodeTrial bs | throw (IO.userError "accepted file failed to decode")
  let claims : Claims := (l,r)
  let expected ← expectations.mapM (locate text)
  ensure (report == oldReport && report.election == some (.kept picked)) "election changed"
  ensure (checkKnown645 bs q (.role oldReport) (.role old)) "old pair rejected"
  ensure (checkKnown646 bs q (.role report) (.role w l r)) "new pair rejected"
  ensure (tokens claims == expected) "receipt does not name the written declaration and token"
  ensure (oldOrigins w == expected.map asOrigin) "wire origins disagree with declared tokens"
  ensure ((← patchWire w (oldOrigins old)) == old) "something besides the four origins changed"
  let some physical := recoverPhysical635 f w picked
    | throw (IO.userError "selected seat has no physical endpoint pair")
  ensure (recoverPhysical635 f old picked == some physical) "physical endpoint pair changed"
  ensure (physical.owner == picked && physical.left.position == 0 && physical.right.position == 1 &&
    physical.left.actual != physical.right.actual && (physicalEdges635 physical).length == 6)
    "physical control did not recover two distinct actual ports and six solver equalities"
  let mut shadow := claims
  for ((origin, token), i) in ((oldOrigins old).zip expected).zipIdx do
    let site := token.site
    let b := bs.extract site.lo site.hi
    ensure (site.lo < site.hi && site.hi <= bs.size && b.data == token.spelling.toUTF8.data &&
      String.fromUTF8? b == some token.spelling) "public origin slice is not the written UTF-8 token"
    IO.println s!"  row {token.row}, default={token.isDefault}, {display origin.site} -> {display site}  {token.spelling}"
    if origin.site != site then
      let shifted := {token with site := origin.site}
      shadow := patchClaim shadow i shifted
      rejects bs q (.role report) w claims (patchClaim claims i shifted)
    for forged in [{token with row := token.row + 1},
        {token with isDefault := !token.isDefault}, {token with spelling := token.spelling ++ "!"}] do
      rejects bs q (.role report) w claims (patchClaim claims i forged)
  if shadow != claims then rejects bs q (.role report) w claims shadow
  for (i, decoy) in decoys do
    let sameSpelling ← locate text decoy
    let some correct := expected[i]? | throw (IO.userError "bad decoy index")
    ensure (sameSpelling.spelling == correct.spelling && sameSpelling.site != correct.site &&
      String.fromUTF8? (bs.extract sameSpelling.site.lo sameSpelling.site.hi) == some correct.spelling)
      "decoy must spell the same token at another declaration"
    rejects bs q (.role report) w claims (patchClaim claims i sameSpelling)
  ensure (!(checkKnown646 bs (q-1) (.role report) (.role w l r))) "accepted a false occurrence"
  ensure (!(checkKnown646 bs q (.role {report with election := some .rejectedK2}) (.role w l r)))
    "accepted a forged K2 verdict"
  if label == "original" then
    ensure (r.ty.site == ⟨797,802⟩ && r.body.site == ⟨862,873⟩) "wrong audited original coordinates"
    let oldBody := old.release.right.body.origin.site
    ensure (old.release.right.ty.origin.site == ⟨800,805⟩ && oldBody == ⟨865,876⟩ &&
      (String.fromUTF8? (bs.extract oldBody.lo oldBody.hi)).isNone)
      "C645 defect did not reproduce on the original blob"
    ensure (bs.data == lateRoleFile646.emit.toUTF8.data) "authored witness is for different bytes"
  IO.println s!"PASS {label}: kept {picked}; checked original bytes, physical pair, and claim mutations"

private def roleControl (dir : System.FilePath) (stem : String) (q : Nat)
    (expected : Option I124.Result) : IO Unit := do
  let bs ← IO.FS.readBinFile (dir / (stem ++ ".yu"))
  let some (.role r,.role old) := runKnown645 bs q | throw (IO.userError "old role control did not run")
  let some (.role c,.role w l rr) := runKnown646 bs q | throw (IO.userError "new role control did not run")
  ensure (r == c && c.election == expected) s!"role result mismatch for {stem}"
  ensure (checkKnown645 bs q (.role r) (.role old) && checkKnown646 bs q (.role c) (.role w l rr))
    "role control was not accepted by both checkers"
  IO.println s!"PASS unchanged role {stem}: {repr expected}"

private def upperControl (dir : System.FilePath) (stem : String) (q : Nat) (kind : String) : IO Unit := do
  let bs ← IO.FS.readBinFile (dir / (stem ++ ".yu"))
  let some (r,old) := runKnown645 bs q | throw (IO.userError "old upper control did not run")
  let some (c,w) := runKnown646 bs q | throw (IO.userError "new upper control did not run")
  ensure (r == c && checkKnown645 bs q r old && checkKnown646 bs q c w) s!"upper result changed for {stem}"
  match r, old, w with
  | .upper (.field ..), .upper v o, .upper vv oo =>
    ensure (kind == "field" && v == vv && o == oo) "field did not preserve full wire"
  | .upper (.companion ..), .upper v o, .upper vv oo =>
    ensure (kind == "companion" && v == vv && o == oo) "companion did not preserve full wire"
  | .upperAmbiguous k a b, .noConsumerWire, .noConsumerWire =>
    ensure (kind == "ambiguity" && k == q && a != b && bs.extract a.lo a.hi == "view".toUTF8 &&
      bs.extract b.lo b.hi == "view".toUTF8) "upper ambiguity did not preserve both written sites"
  | _, _, _ => throw (IO.userError s!"wrong upper route for {stem}")
  IO.println s!"PASS unchanged upper {stem}: {kind}"

private def ty (row : Nat) (header slot spelling : String) (defaulted : Bool) : OriginExpectation :=
  ⟨row,header,"    type " ++ slot ++ " = ",spelling,defaulted⟩

private def body (row : Nat) (header method unquoted : String) (defaulted : Bool) : OriginExpectation :=
  ⟨row,header,"    our x." ++ method ++ " u = ","\"" ++ unquoted ++ "\"",defaulted⟩

def main (args : List String) : IO Unit := do
  let [original, fixtureDir, designDir] := args
    | throw (IO.userError "expected original file, fixture dir, and design dir")
  let fixtureDir : System.FilePath := fixtureDir
  let design : System.FilePath := designDir
  let roleFixtures := design / "i125-c643" / "fixtures"
  let upperFixtures := design / "i130-c645" / "fixtures"
  let readFixture := fun name => IO.FS.readBinFile (fixtureDir / (name ++ ".yu"))
  let left := "role LeftLabel 'x:"
  let right := "role RightLabel 'x:"
  roleCase "original" (← IO.FS.readBinFile original) 12
    [ty 7 "impl LeftLabel seed:" "out" "rose" false, body 7 "impl LeftLabel seed:" "left_label" "明示左" false,
     ty 13 right "note" "azure" true, body 13 right "right_label" "既定右" true]
    [(0, ty 4 left "out" "rose" true)]
  roleCase "late-type-default-body" (← readFixture "late-type-default-body") 11
    [ty 4 left "out" "poppy" true, body 7 "impl LeftLabel seed_cluster:" "left_label" "同じ左🐚" false,
     ty 13 "impl RightLabel seed_cluster:" "note" "indigo_for_type" false,
     body 12 right "right_label" "栞é𠮷—右" true]
    [(1, body 4 left "left_label" "同じ左🐚" true), (2, ty 12 right "note" "indigo_for_type" true)]
  roleCase "default-type-explicit-body" (← readFixture "default-type-explicit-body") 12
    [ty 7 "impl LeftLabel kernel:" "out" "coral_palette" false, body 4 left "left_label" "亀🐢の既定左" true,
     ty 13 right "note" "sable_wide" true, body 8 "impl RightLabel kernel:" "right_label" "右は明示é🦊" false]
    [(3, body 13 right "right_label" "右は明示é🦊" true)]
  roleCase "late-explicit-child" (← readFixture "late-explicit-child") 11
    [ty 4 left "out" "peony" true, body 4 left "left_label" "亀🐢の既定左" true,
     ty 13 "impl RightLabel sprout:" "note" "sea_glass" false,
     body 13 "impl RightLabel sprout:" "right_label" "後置 🎻 右" false]
    [(2, ty 12 right "note" "sea_glass" true), (3, body 12 right "right_label" "後置 🎻 右" true)]
  let unicode ← readFixture "multibyte-identifier"
  let ascii ← readFixture "default-type-explicit-body"
  let some text := String.fromUTF8? unicode | throw (IO.userError "expected well-formed Unicode fixture")
  ensure (text.replace "藍界" "sable_wide" == String.fromUTF8! ascii && !identifier "藍界" &&
    (decodeTrial unicode).isNone && (runKnown645 unicode 16).isNone && (runKnown646 unicode 16).isNone)
    "Unicode identifier control crossed the ASCII identifier boundary"
  IO.println "PASS Unicode identifier: valid UTF-8, isolated lexical rejection in both cycles"
  for (stem,q,result) in [
      ("one-impl-two-role-names",16,some (.kept 13)),
      ("one-role-k2-other-role-safe",17,some .rejectedK2),
      ("same-role-k2-reordered",17,some .rejectedK2),
      ("two-roles-both-safe",17,some .ambiguous),
      ("two-roles-both-safe-reordered",17,some .ambiguous),
      ("role-no-applicable-impl",16,none)] do
    roleControl roleFixtures stem q result
  upperControl roleFixtures "upper-field-skips-role-root-k2" 16 "field"
  upperControl upperFixtures "upper-companion-wins-late-default-holder" 17 "companion"
  upperControl upperFixtures "companion-field-and-method-share-name" 17 "ambiguity"
  let outside ← IO.FS.readBinFile (upperFixtures / "upper-unrelated-visible-impl.yu")
  for (bs,q,label) in [(ByteArray.empty,0,"empty"), ("garbage\n".toUTF8,0,"garbage"),
      (⟨#[255,192,0]⟩,0,"invalid UTF-8"), (outside,17,"upper scope rejection")] do
    ensure ((runKnown645 bs q).isNone && (runKnown646 bs q).isNone) s!"unexpected accepted input for {label}"
    IO.println s!"PASS unchanged rejection {label}"
