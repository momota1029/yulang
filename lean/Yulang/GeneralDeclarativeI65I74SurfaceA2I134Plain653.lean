import Yulang.GeneralDeclarativeI65I74SurfaceA2I134Election653

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653

structure WrittenReleaseStub where
  recurse : I121.Rec
  release : Call
  origin : FileSite

/-- Structural source stub only. C133/C635 producer typing and release
soundness are separate obligations. -/
def ReleaseStubWritten (e : ReadEntry) (w : WrittenReleaseStub) : Prop :=
  ∃ (calls recur : Block) (rest : List Block) (pd co : String),
    e.core.reverse = calls::recur::rest ∧ split2 calls.text "\n" = some (pd,co) ∧
    I121.parseRec recur.text = some w.recurse ∧ parseCall pd = some (.call w.release) ∧
    recur.text = w.recurse.emit ∧ pd = w.release.emit ∧ w.recurse.callee = w.recurse.name ∧
    w.recurse.argument = w.recurse.param ∧ w.origin = recur.origin

def readReleaseStub (e : ReadEntry) : Option WrittenReleaseStub := do
  let calls::recur::_ := e.core.reverse | none
  let (pd,_) ← split2 calls.text "\n"
  let rr ← I121.parseRec recur.text
  let .call caller ← parseCall pd | none
  if recur.text = rr.emit ∧ pd = caller.emit ∧ rr.callee = rr.name ∧ rr.argument = rr.param then
    some ⟨rr,caller,recur.origin⟩ else none

theorem release_stub_exact (e : ReadEntry) (w : WrittenReleaseStub) :
    readReleaseStub e = some w ↔ ReleaseStubWritten e w := by
  constructor
  · intro h
    unfold readReleaseStub at h
    split at h
    next calls recur rest whole =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨pd,co⟩,hf,rr,hr,decl,hd,final⟩ := h
      cases decl with
      | enum => contradiction
      | role => contradiction
      | impl => contradiction
      | call caller =>
        change (if recur.text = rr.emit ∧ pd = caller.emit ∧ rr.callee = rr.name ∧
          rr.argument = rr.param then some (⟨rr,caller,recur.origin⟩ : WrittenReleaseStub)
          else none) = some w at final
        split at final
        · rename_i ok
          cases Option.some.inj final
          exact ⟨calls,recur,rest,pd,co,whole,hf,hr,hd,ok.1,ok.2.1,ok.2.2.1,ok.2.2.2,rfl⟩
        · contradiction
    next => contradiction
  · rintro ⟨calls,recur,rest,pd,co,whole,hf,hr,hd,ok1,ok2,ok3,ok4,loc⟩
    cases w
    simp_all [readReleaseStub]

def enumReads (e : ReadEntry) (n : String) : List (Located Decl629) :=
  (readsAt parseDecl629 e.core.dropLast).filter
    (fun p => match p.2 with | .enum k _ => k == n | _ => false)

/-- The original receiver's shapes carry original block ordinals for
cyclic shapes, not normalized producer-wire node numbers. For the atom
branch the unique enum is searched in the actual entry prefix. -/
def ReceiverShapeWritten (e : ReadEntry) (a : WrittenArg) (x : Shape) : Prop :=
  match a with
  | .atom n t =>
    ∃ b, enumReads e n = [(b,.enum n t)] ∧ b.text = (Decl629.enum n t).emit ∧ x = .nominal n
  | .direct c b => ∃ w, ReleaseStubWritten e w ∧
      c = w.recurse.name ∧ b = w.release.binding ∧ x = .cycle w.origin.row
  | .listed c b => ∃ w, ReleaseStubWritten e w ∧
      c = w.recurse.name ∧ b = w.release.binding ∧ x = .list (.cycle w.origin.row)
  | .record l c b => ∃ w, ReleaseStubWritten e w ∧
      c = w.recurse.name ∧ b = w.release.binding ∧ x = .record l (.cycle w.origin.row)

def atomShape (e : ReadEntry) (n t : String) : Option Shape := do
  let (b,.enum k tag) ← unique (enumReads e n) | none
  if k = n ∧ tag = t ∧ b.text = (Decl629.enum n t).emit then some (.nominal n) else none

def recShape (e : ReadEntry) (c b : String) (wrap : Shape → Shape) : Option Shape := do
  let w ← readReleaseStub e
  if c = w.recurse.name ∧ b = w.release.binding then some (wrap (.cycle w.origin.row)) else none

def readReceiverShape (e : ReadEntry) : WrittenArg → Option Shape
  | .atom n t => atomShape e n t
  | .direct c b => recShape e c b id
  | .listed c b => recShape e c b .list
  | .record l c b => recShape e c b (.record l)

theorem atom_shape_exact (e : ReadEntry) (n t : String) (x : Shape) :
    atomShape e n t = some x ↔ ReceiverShapeWritten e (.atom n t) x := by
  constructor
  · intro h
    unfold atomShape at h
    obtain ⟨⟨b,decl⟩,reads,rest⟩ := Option.bind_eq_some_iff.mp h
    cases decl with
    | role => contradiction
    | impl => contradiction
    | enum k tag =>
      change (if k = n ∧ tag = t ∧ b.text = (Decl629.enum n t).emit then
        some (.nominal n : Shape) else none) = some x at rest
      split at rest
      · rename_i ok
        cases Option.some.inj rest
        obtain ⟨rfl,rfl,ht⟩ := ok
        exact ⟨b,(unique_exact _ _).mp reads,ht,rfl⟩
      · contradiction
  · rintro ⟨b,hb,ht,rfl⟩
    simp [atomShape,(unique_exact _ _).mpr hb,ht]

theorem rec_shape_exact (e : ReadEntry) (c b : String) (wrap : Shape → Shape) (x : Shape) :
    recShape e c b wrap = some x ↔ ∃ w, ReleaseStubWritten e w ∧
      c = w.recurse.name ∧ b = w.release.binding ∧ x = wrap (.cycle w.origin.row) := by
  constructor
  · intro h
    unfold recShape at h
    obtain ⟨w,read,rest⟩ := Option.bind_eq_some_iff.mp h
    split at rest
    · rename_i eq
      exact ⟨w,(release_stub_exact _ _).mp read,eq.1,eq.2,(Option.some.inj rest).symm⟩
    · contradiction
  · rintro ⟨w,read,hc,hb,rfl⟩
    simp [recShape,(release_stub_exact _ _).mpr read,hc,hb]

theorem receiver_shape_exact (e : ReadEntry) (a : WrittenArg) (x : Shape) :
    readReceiverShape e a = some x ↔ ReceiverShapeWritten e a x := by
  cases a
  · exact atom_shape_exact _ _ _ _
  all_goals exact rec_shape_exact _ _ _ _ _

def readEntryRole (s : String) : Option Role2 := do
  let h::lines := splitAll s "\n" | none
  let d ← parseRole2 h lines
  if d.emit = s then some d else none

def plainRowBody (name : String) (s : String) : Bool :=
  match splitAll s "\n" with
  | [_,line] =>
    match unframe line ("    our x." ++ name ++ " y = ") "" >>= parseBody with
    | some (.string string) => line == ("    our x." ++ name ++ " y = " ++ (Body.string string).emit)
    | _ => false
  | _ => false

def normalizeHeader (b : Block) : String := (readImplIntro b).elim b.text (·.spelling)

def plainLoadedOK (roles : List Role2) (a : ArgumentRead) (s : OriginalFile × Block) : Bool :=
  let names := roles.map (·.declaration.name)
  if implOfRole (normalizeHeader s.2) names then
    match readHead s.1 s.2 with
    | none => false
    | some h => (h.head.nominal == a.nominal) &&
      (unique (roles.filter (fun d => d.declaration.name == h.head.role))).any
        (fun d => d.arity == 2 && d.declaration.method == a.call.method &&
          d.declaration.types.isEmpty && d.declaration.returns == "str") &&
      plainRowBody a.call.method s.2.text
  else (readHead s.1 s.2).isNone

/-- Scope guard, not a negative result. No competing binary head shape or
row-where elaboration is silently approximated by the plain election.
The inherited full static/producer judgments are not verified by this guard. -/
def plainScope (r : ReadEntry) (a : ArgumentRead) : Bool :=
  let ds := r.core.filter (fun b => declaresMulti b.text)
  match ds.mapM (fun b => readEntryRole b.text) with
  | none => false
  | some roles =>
    let names := roles.map (·.declaration.name)
    decide names.Nodup &&
      !(r.core.any (fun b => implOfRole (normalizeHeader b) names)) &&
      (sitesIn r).all (plainLoadedOK roles a)

structure PlainRead where
  input : InputRead
  receiver : Shape
  election : OriginalElection
  deriving DecidableEq, Repr

/-- Reads original bytes only. Neither projected files nor decision from
the legacy matcher is consulted. This is an election slice, not a whole
compiler verdict or the full I-133 static/producer judgment. -/
def runPlainElection (files : List OriginalFile) (q : OriginalOccurrence) : Option PlainRead := do
  let entry ← readEntry files q.path
  let p ← guardedInput files q
  if plainScope entry p.argument then
    let v ← readReceiverShape entry p.argument.call.receiver
    return ⟨p,v,plainElection v p.visible⟩
  else none

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
