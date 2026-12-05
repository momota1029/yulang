import Yulang.GeneralDeclarativeI65I74SurfaceA2I125UpperBytes643

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125Upper643

set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

def UpperForm.rowShift : UpperForm → Nat
  | .field _ => 0
  | .companion _ _ => 1

/-- Temporary token used only to access the unchanged single-release
prelude through the older reader. It is never a receiver input. The actual
receiver and ordinary operand are in different original byte sites below. -/
def preludeOnlyReceiver : WrittenArg := .atom "unusedPreludeReceiver" "unused"

def UpperDoc.preludeOnlyText (d : UpperDoc) : String :=
  d.prelude ++ "\n" ++ d.callPrefix ++ preludeOnlyReceiver.emit ++
    d.callMiddle ++ d.ordinary.emit ++ ")\n"

def UpperDoc.preludeShift (d : UpperDoc) : Nat := d.form.extra.utf8ByteSize

def UpperDoc.relocatePrelude (d : UpperDoc) (s : Site) : Site :=
  ⟨d.preludeShift + s.lo,d.preludeShift + s.hi⟩

/-- Any site wholly inside the kept prelude transports to an identical
byte window. In particular the relocation never asserts that the synthetic
receiver or a suffix after it has the same position. -/
theorem kept_prelude_window (d : UpperDoc) (s : Site) (hi : s.hi ≤ (d.prelude ++ "\n").utf8ByteSize) :
    d.emit.toUTF8.extract (d.relocatePrelude s).lo (d.relocatePrelude s).hi =
      d.preludeOnlyText.toUTF8.extract s.lo s.hi := by
  let pre := (d.prelude ++ "\n").toUTF8
  let more := d.form.extra.toUTF8
  let actual := (d.callLine ++ "\n").toUTF8
  let shadow := (d.callPrefix ++ preludeOnlyReceiver.emit ++ d.callMiddle ++
    d.ordinary.emit ++ ")\n").toUTF8
  have real : d.emit.toUTF8 = more ++ (pre ++ actual) := by
    simp [UpperDoc.emit,UpperDoc.callSitePrefix,more,pre,actual,
      String.toUTF8_eq_toByteArray,String.toByteArray_append,ByteArray.append_assoc,
      String.append_assoc]
  have virt : d.preludeOnlyText.toUTF8 = pre ++ shadow := by
    simp [UpperDoc.preludeOnlyText,pre,shadow,String.toUTF8_eq_toByteArray,
      String.toByteArray_append,ByteArray.append_assoc,String.append_assoc]
  rw [real,virt]
  change (more ++ (pre ++ actual)).extract (d.preludeShift+s.lo) (d.preludeShift+s.hi) = _
  have e : d.preludeShift = more.size := by simp [UpperDoc.preludeShift,more,
    String.toUTF8_eq_toByteArray]
  have k : s.hi - pre.size = 0 := Nat.sub_eq_zero_of_le (by
    simpa [pre,String.toUTF8_eq_toByteArray] using hi)
  rw [e,ByteArray.extract_append_size_add]
  rw [ByteArray.extract_append (as:=pre),ByteArray.extract_append (as:=pre), k]
  have empty (a : ByteArray) : a.extract (s.lo - pre.size) 0 = ByteArray.empty :=
    ByteArray.extract_eq_empty_iff.mpr (by simp)
  rw [empty actual, empty shadow]

/-- Written operand name/callee, with the exact scope spelling. These are
not matching evidence from any role goal. -/
def recursiveArgument : WrittenArg → Option (String × String × String)
  | .atom .. => none
  | .direct c a => some ("",c,a)
  | .listed c a => some ("[",c,a)
  | .record l c a => some ("{" ++ l ++ ": ",c,a)

def argumentUse (d : UpperDoc) (f : Source2) : Option Site := do
  let (before,callee,binding) ← recursiveArgument d.ordinary
  if callee = f.recursion.name ∧ binding = f.producer.binding then
    some (I122.slice (d.argumentSite.lo + (before ++ callee ++ " ").utf8ByteSize) binding)
  else none

def reservesUpperName (name : String) : Row2 → Bool
  | .legacy (.enum n _) => n == name
  | .legacy (.role r) => r.name == name
  | .role r => r.declaration.name == name
  | _ => false

def nominalConstructionOK (d : UpperDoc) (f : Source2) : Bool :=
  match d.form with
  | .field _ => true
  | .companion _ v =>
    -- A failed unique lookup is insufficient here: duplicated declarations
    -- with the same owner still occupy the name.
    !f.rows.any (reservesUpperName v.owner) &&
      ((getEnum f.shadow v.inputEnum).map Prod.snd == some v.tag)

def isLegacyRow : Row2 → Bool
  | .legacy _ => true
  | _ => false

def UpperDoc.legacyLength (f : Source2) : Nat := (f.rows.takeWhile isLegacyRow).length

/-- The surrounding producer release is the already proved single release,
at the prelude-local coordinates. The map below converts its conserved
prefix sites, and the final operand site is recomputed from original bytes.
There is intentionally no role tape, role dictionary, or role projection. -/
structure UpperWire where
  release : GroundRelease
  rawRead : I121.FreshRead
  graph : I121.FreshGraph
  shiftedPrelude : Nat
  origin : Site
  receiver : Site
  originalUse : Site
  actualArg : Site
  requested : Site
  deriving DecidableEq, Repr

inductive UpperReport where
  | field (call : Nat) (member : Site)
  | companion (call : Nat) (owner : String) (member : Site)
  deriving DecidableEq, Repr

def tellUpper (d : UpperDoc) (q : Nat) : UpperReport :=
  match d.form with
  | .field _ => .field q d.memberSite
  | .companion c _ => .companion q c.owner d.memberSite

/-- Static well-formedness of a declared method is not an application to
the consumer. This function reads declaration rows only, with no InputSite,
ordinary head inspection, election or K2. -/
def checkStaticDeclAt (f : Source2) (i : Nat) : Bool :=
    match f.rows[i]? with
    | some (.impl d) =>
      match getRole2 f d.role with
      | none => false
      | some (ri,r) =>
        (getBody f.shadow i ri r.declaration
          ⟨d.role,.listVar "shadow",d.wheres.map aWhereShadow,d.outputs,d.body⟩).isSome &&
          d.wheres.all (validateWhereUnique632 f d) &&
          decide (d.heads.flatMap Pat.vars).Nodup && validConsumerOutputs f d r
    | _ => true

def checkStaticDecls (f : Source2) : Bool :=
  validMultiArities f && (List.range f.rows.length).all (checkStaticDeclAt f)

private theorem one_static_decl_exact {f : Source2} {i ri : Nat} {d : Impl2} {r : Role2}
    (atRow : f.rows[i]? = some (.impl d))
    (roleLookup : getRole2 f d.role = some (ri,r)) :
    checkStaticDeclAt f i = true ↔ MultiBodyWritten f d r ∧
      (d.heads.flatMap Pat.vars).Nodup ∧ ∀ w ∈ d.wheres, RawWhereWritten f d w := by
  let witness : Seat2 := ⟨i,ri,[],[],[]⟩
  have rr := ((multiRole_lookup_iff _ _ _ _).mp roleLookup).1
  have md := repaired_metadata_present_exact633 (s := witness) atRow rr
  have atRole := (role_position_iff f ri r).mpr rr
  have guard :
      checkStaticDeclAt f i = true ↔ ∃ o, meta2WithUniqueMembersI124 f witness = some o := by
    unfold checkStaticDeclAt meta2WithUniqueMembersI124
    dsimp only [witness]
    simp only [atRow,roleLookup,Option.bind_eq_bind,Option.bind_some,atRole]
    cases h : getBody f.shadow i ri r.declaration
      ⟨d.role,.listVar "shadow",d.wheres.map aWhereShadow,d.outputs,d.body⟩
    · simp
    · simp only [Option.isSome_some,Bool.true_and,Option.bind_some,Bool.and_eq_true]
      by_cases wh : d.wheres.all (validateWhereUnique632 f d) = true <;>
      by_cases nd : (d.heads.flatMap Pat.vars).Nodup <;>
      by_cases co : validConsumerOutputs f d r = true <;> simp [wh,nd,co]
  exact guard.trans md

/-- Every consumer impl is checked statically, even if no role goal is
allowed to run. The characterization uses declaration evidence only. -/
theorem static_declarations_written (f : Source2) :
    checkStaticDecls f = true ↔ WrittenDecls635 f := by
  simp only [checkStaticDecls,Bool.and_eq_true,List.all_eq_true,List.mem_range]
  constructor
  · rintro ⟨ar,all⟩ j d row
    obtain ⟨ri,r,head,len⟩ := (arity_guard_exact633 f).mp ar j d row
    have rp := (multiRole_lookup_iff _ _ _ _).mpr head.2.1
    have bound := (List.getElem?_eq_some_iff.mp row).1
    obtain ⟨b,n,w⟩ := (one_static_decl_exact row rp).mp (all j bound)
    exact ⟨ri,r,head,len,n,b,w⟩
  · intro h
    refine ⟨(arity_guard_exact633 f).mpr (fun j d row => ?_),?_⟩
    · obtain ⟨ri,r,hd,len,_,_,_⟩ := h j d row
      exact ⟨ri,r,hd,len⟩
    · intro j _
      cases row : f.rows[j]? with
      | none => simp [checkStaticDeclAt,row]
      | some r =>
        cases r with
        | legacy _ | role _ => simp [checkStaticDeclAt,row]
        | impl d =>
          obtain ⟨ri,r,hd,_,n,b,w⟩ := h j d row
          exact (one_static_decl_exact row ((multiRole_lookup_iff _ _ _ _).mpr hd.2.1)).mpr ⟨b,n,w⟩

def runUpperFor (d : UpperDoc) (q : Nat) : Option (UpperReport × UpperWire) := do
  if !(ownUpperMember d) then none else
    let f ← decodeTrial d.preludeOnlyText.toUTF8
    if q != f.consumerRow + d.form.rowShift || !validGroundSeparation f ||
        !nominalConstructionOK d f || !checkStaticDecls f then none else
      let use ← argumentUse d f
      if !I121.checkRecUse (recView f.shadow) then none else
        let p ← projectionAt f.shadow
        let b ← produce f.shadow p
        if p.owner != b.base.root ||
          !(b.base.root < UpperDoc.legacyLength f && b.base.left < UpperDoc.legacyLength f &&
            b.base.right < UpperDoc.legacyLength f) then none else
          let a ← read f.shadow b
          let g ← fresh f.shadow a
          let g' : I121.FreshGraph := {g with
            fieldSite := d.relocatePrelude f.fieldSite
            recCallSite := d.relocatePrelude f.recCallSite}
          return (tellUpper d q,⟨b,a,g',d.preludeShift,d.memberSite,d.receiverSite,
            use,d.argumentSite,d.requestSite⟩)

def runUpper (bytes : ByteArray) (q : Nat) : Option (UpperReport × UpperWire) :=
  readUpperDoc bytes >>= fun d => runUpperFor d q

def checkUpper (bytes : ByteArray) (q : Nat) (r : UpperReport) (w : UpperWire) : Bool :=
  decide (runUpper bytes q = some (r,w))

/-- State which original bytes a completed upper wire points to. This is
separate from proving every independent prelude guard for the top-level
I-125 fixed statement. -/
def UpperMemberWire (bytes : ByteArray) (d : UpperDoc) (w : UpperWire) : Prop :=
  w.origin = d.memberSite ∧ w.receiver = d.receiverSite ∧ w.actualArg = d.argumentSite ∧
  w.requested = d.requestSite ∧
  bytes.extract w.origin.lo w.origin.hi = d.request.toUTF8 ∧
  bytes.extract w.receiver.lo w.receiver.hi = d.form.receiver.toUTF8 ∧
  bytes.extract w.actualArg.lo w.actualArg.hi = d.ordinary.emit.toUTF8 ∧
  bytes.extract w.requested.lo w.requested.hi = d.request.toUTF8

theorem accepted_upper_member_origin {bytes : ByteArray} {q : Nat}
    {c : UpperReport} {w : UpperWire} (ok : checkUpper bytes q c w = true) :
    ∃ d, bytes = d.emit.toUTF8 ∧ WrittenUpperMember d ∧
      c = tellUpper d q ∧ UpperMemberWire bytes d w := by
  obtain ⟨d,decoded,ran⟩ := Option.bind_eq_some_iff.mp (of_decide_eq_true ok)
  have eq := read_upper_accepts_whole_bytes decoded
  unfold runUpperFor at ran
  by_cases mem : ownUpperMember d = true
  · have written := (own_member_exact d).mp mem
    simp only [mem,Bool.not_true,Bool.false_eq_true,ite_false] at ran
    obtain ⟨f,_,ran⟩ := Option.bind_eq_some_iff.mp ran
    split at ran
    · contradiction
    obtain ⟨use,_,ran⟩ := Option.bind_eq_some_iff.mp ran
    split at ran
    · contradiction
    obtain ⟨p,_,ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨b,_,ran⟩ := Option.bind_eq_some_iff.mp ran
    split at ran
    · contradiction
    obtain ⟨a,_,ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨g,_,ran⟩ := Option.bind_eq_some_iff.mp ran
    have full := Option.some.inj ran
    have cc := congrArg Prod.fst full
    have ww := congrArg Prod.snd full
    refine ⟨d,eq,written,cc.symm,?_⟩
    dsimp only at ww
    rw [← ww]
    exact ⟨rfl,rfl,rfl,rfl,upper_byte_origin eq written⟩
  · have v : ownUpperMember d = false := by cases h : ownUpperMember d <;> simp_all
    simp [v] at ran

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125Upper643
