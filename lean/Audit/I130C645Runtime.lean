import Yulang.GeneralDeclarativeI65I74SurfaceA2I130Proof645

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open I125Upper643

def bytes645 (stem : String) : IO ByteArray := do
  let p : System.FilePath := "../notes/design/i130-c645/fixtures/" ++ stem ++ ".yu"
  if ← p.pathExists then IO.FS.readBinFile p
  else IO.FS.readBinFile ("../notes/design/i125-c643/fixtures/" ++ stem ++ ".yu")

/-- Apply the frozen scope and both kernel-checked implications to the
actual bytes and exact output tested by the IO runner. -/
theorem apply_fixed645 (bs : ByteArray) (q : Nat) (r : MethodReport645) (w : MethodWire645)
    (ok : checkKnown645 bs q r w = true) :
    ∃ src, SourceWritten645 bs q src ∧ AnswerWritten645 bs q src r w ∧
      ∃ a v, AnswerWritten645 bs q src a v ∧ checkKnown645 bs q a v = true := by
  obtain ⟨src,scope,answer⟩ := (scoped_known_original_holds645 bs q).2 r w ok
  exact ⟨src,scope,answer,(scoped_known_original_holds645 bs q).1 src scope⟩

theorem outside_has_no_source645 (bs : ByteArray) (q : Nat)
    (no : runKnown645 bs q = none) : ∀ src, ¬ SourceWritten645 bs q src := by
  intro src hs
  obtain ⟨r,w,_,found⟩ := (scoped_known_original_holds645 bs q).1 src hs
  have h : runKnown645 bs q = some (r,w) := of_decide_eq_true found
  rw [no] at h
  contradiction

def verifyCase645 (bs : ByteArray) (q : Nat) (r : MethodReport645)
    (w : MethodWire645) : IO Unit := do
  if h : checkKnown645 bs q r w = true then
    let _proof := apply_fixed645 bs q r w h
    pure ()
  else
    throw (IO.userError "exact original replay failed")

def require645 (ok : Bool) (why : String) : IO Unit :=
  unless ok do throw (IO.userError why)

def checkToken645 (bs : ByteArray) (w : WrittenToken645) : Bool :=
  if h : tokenBytes645 bs w = true then
    let _checked : OriginalTokenBytes645 bs w := (token_bytes_exact645 bs w).mp h
    true
  else false

/-- The audit's three counterexamples to the intended stronger reading are
not refutations of the actual old frozen statement. -/
theorem accepted_old_claim_still_has_old_witness645 (bs : ByteArray) (q : Nat)
    (r : UpperReport) (w : UpperWire) (ok : checkKnown643 bs q (.first r) (.first w) = true) :
    ∃ src, ScopedMethodWritten643 bs q src ∧ MethodAnswerWritten643 bs q src (.first r) (.first w) :=
  (scoped_known_method_priority_holds643 bs q).2 (.first r) (.first w) ok

def verifyOldClaim645 (bs : ByteArray) (q : Nat) (r : UpperReport) (w : UpperWire) : IO Unit := do
  if h : checkKnown643 bs q (.first r) (.first w) = true then
    let _oldWitness := accepted_old_claim_still_has_old_witness645 bs q r w h
    pure ()
  else throw (IO.userError "old scoped claim unexpectedly did not pass")

def testUpper645 (stem : String) (q : Nat) (companion : Bool)
    (late : Option (Nat × Nat)) : IO Unit := do
  let bs ← bytes645 stem
  let some (.upper r,.upper w o) := runKnown645 bs q
    | throw (IO.userError s!"no unique upper {stem}")
  match r with
  | .field .. => require645 (!companion) "expected companion"
  | .companion _ owner _ => require645 (companion && owner == "upperbox") "wrong owner"
  let some (.first oldC,.first old) := runKnown643 bs q
    | throw (IO.userError "old upper preflight did not reach producer")
  verifyOldClaim645 bs q oldC old
  verifyCase645 bs q (.upper r) (.upper w o)
  require645 (!(checkKnown645 bs (q-1) (.upper r) (.upper w o))) "wrong occurrence accepted"
  require645 ([o.left.ty,o.left.body,o.right.ty,o.right.body].all (checkToken645 bs))
    "one token is not original"
  require645 (w.release.right.ty.origin.site == o.right.ty.site &&
    w.release.right.body.origin.site == o.right.body.site &&
    w.rawRead.grant.useSite == o.readUse &&
    (bs.extract o.readUse.lo o.readUse.hi).data == "prepared".toUTF8.data) "published wire lost receipt"
  require645 (!o.left.ty.isDefault && !o.left.body.isDefault &&
    o.right.ty.isDefault && o.right.body.isDefault &&
    o.right.ty.spelling == "azure" && o.right.body.spelling == "\"既定右\"") "unexpected override/default"
  if let some (ty,body) := late then
    let shift := old.shiftedPrelude
    let oldTy : Site := ⟨old.release.right.ty.origin.site.lo + shift,
      old.release.right.ty.origin.site.hi + shift⟩
    let oldBody : Site := ⟨old.release.right.body.origin.site.lo + shift,
      old.release.right.body.origin.site.hi + shift⟩
    require645 (o.right.ty.site.lo == ty && o.right.body.site.lo == body &&
      oldTy != o.right.ty.site && oldBody != o.right.body.site) "displacement did not reproduce"
    let ty : WrittenToken645 := {o.right.ty with site := oldTy}
    let body : WrittenToken645 := {o.right.body with site := oldBody}
    let forged : OriginalReleaseRead645 := {o with right := {o.right with ty := ty, body := body}}
    require645 (!(checkKnown645 bs q (.upper r) (.upper w forged)) &&
      !(checkKnown645 bs q (.upper r) (.upper (publicUpper645 w forged) o)) &&
      !(checkKnown645 bs q (.upper r) (.upper (publicUpper645 w forged) forged)))
      "accepted adapter coordinates in an original wire"
    IO.println s!"PASS {stem}: type {oldTy.lo}..{oldTy.hi} -> {o.right.ty.site.lo}..{o.right.ty.site.hi}; body {oldBody.lo}..{oldBody.hi} -> {o.right.body.site.lo}..{o.right.body.site.hi}; forged wire and receipt rejected"
  else
    IO.println s!"PASS {stem}: original type/body and read receipt; role preempted"

def testCollision645 : IO Unit := do
  let bs ← bytes645 "companion-field-and-method-share-name"
  let some (.first (.companion q _ site),.first old) := runKnown643 bs 17
    | throw (IO.userError "did not reproduce old companion winner")
  verifyOldClaim645 bs 17 (.companion q "upperbox" site) old
  let some (.upperAmbiguous k field meth,.noConsumerWire) := runKnown645 bs 17
    | throw (IO.userError "new call not ambiguous")
  require645 (q == k && site == meth && field != meth &&
    (bs.extract field.lo field.hi).data == "view".toUTF8.data &&
    (bs.extract meth.lo meth.hi).data == "view".toUTF8.data) "missing written candidates"
  verifyCase645 bs 17 (.upperAmbiguous k field meth) .noConsumerWire
  require645 (!(checkKnown645 bs 17 (.upperAmbiguous k meth field) .noConsumerWire) &&
    !(checkKnown645 bs 17 (.upper (.companion q "upperbox" site))
      (.upper old ⟨⟨⟨0,⟨0,0⟩,"",false⟩,⟨0,⟨0,0⟩,"",false⟩⟩,
        ⟨⟨0,⟨0,0⟩,"",false⟩,⟨0,⟨0,0⟩,"",false⟩⟩,⟨0,0⟩⟩)))
    "old winner or swapped candidates accepted"
  IO.println "PASS companion-field-and-method-share-name: old companion winner reproduced; new ambiguity has no consumer wire; swapped declaration sites/old winner rejected"

def testRole645 (stem : String) (q : Nat) (want : Option I124.Result) : IO Unit := do
  let bs ← bytes645 stem
  let some (.role r,.role w) := runKnown645 bs q | throw (IO.userError "role route missing")
  require645 (r.election == want) "wrong role result"
  verifyCase645 bs q (.role r) (.role w)
  if stem == "one-impl-two-role-names" then
    let some f := decodeTrial bs | throw (IO.userError "missing original role input")
    let some (Row2.impl imp) := f.rows[13]? | throw (IO.userError "missing selected written impl")
    require645 (imp.role == "Visit") "selected impl is not Visit"
  require645 (!(checkKnown645 bs q (.role {r with election := if want == some .ambiguous then some (.kept 13) else some .ambiguous}) (.role w)) &&
    !(checkKnown645 bs q (.role r) .noConsumerWire)) "forged role result or no-wire accepted"
  IO.println s!"PASS {stem}: role result {repr want}; altered claims rejected"

def no645 (stem : String) (q : Nat) : IO Unit := do
  let bs ← bytes645 stem
  if h : runKnown645 bs q = none then
    let _noSource := outside_has_no_source645 bs q h
    IO.println s!"PASS {stem}: outside the retained source fragment"
  else throw (IO.userError "unexpected fallback or broadening")

def scopeControls645 : IO Unit := do
  let a ← bytes645 "upper-unrelated-visible-impl"
  let some d := readUpperDoc a | throw (IO.userError "unrelated impl should parse")
  let some f := decodeTrial d.preludeOnlyText.toUTF8 | throw (IO.userError "unrelated impl prelude should parse")
  require645 (ownUpperMember d && checkStaticDeclAt f 14 && !(validMultiArities f)) "did not isolate unrelated role application guard"
  let b ← bytes645 "companion-requested-member-missing"
  let some n := readUpperDoc b | throw (IO.userError "unmatched member envelope should parse")
  let some nf := decodeTrial n.preludeOnlyText.toUTF8 | throw (IO.userError "unmatched member prelude should parse")
  require645 (!ownUpperMember n && checkStaticDecls nf &&
    (decodeTrial b).isNone) "missing upper member should fail before fallback to old grammar"
  IO.println "PASS scope guards isolated: unrelated binary impl passes its declaration check; extended missing member cannot fall back to legacy parsing"

def main : IO Unit := do
  testUpper645 "upper-field-wins" 16 false none
  testUpper645 "upper-field-skips-role-root-k2" 16 false none
  testUpper645 "upper-companion-wins" 17 true none
  testCollision645
  testUpper645 "upper-field-wins-late-default-holder" 16 false (some (797,862))
  testUpper645 "upper-companion-wins-late-default-holder" 17 true (some (880,945))
  testRole645 "one-impl-two-role-names" 16 (some (.kept 13))
  testRole645 "one-role-k2-other-role-safe" 17 (some .rejectedK2)
  testRole645 "same-role-k2-reordered" 17 (some .rejectedK2)
  testRole645 "two-roles-both-safe" 17 (some .ambiguous)
  testRole645 "two-roles-both-safe-reordered" 17 (some .ambiguous)
  testRole645 "role-no-applicable-impl" 16 none
  no645 "upper-unrelated-visible-impl" 17
  no645 "companion-requested-member-missing" 17
  no645 "upper-alien-owner" 17
  no645 "upper-private-companion" 17
  no645 "upper-wrong-constructor-tag" 17
  no645 "upper-duplicate-nominal-owner" 19
  no645 "old-field-not-callable" 16
  scopeControls645
