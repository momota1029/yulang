import Yulang.GeneralDeclarativeI65I74SurfaceA2I134UpperTransport655

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

open C653 C654 I125Upper643 I133

def upperPreludeSideBlock655 (x : BoundRow655) (b : Block) : Bool :=
  b.origin.row == x.declarationAt.row || b.origin.row == x.callbackAt.row ||
  b.origin.row == x.constructorAt.row || (readAct b.text).isSome ||
  (declaresMulti b.text && (readEntryRole b.text).isSome) || (parseCompanionBlock655 b).isSome

def readUpperPrelude655 (x : BoundRow655) : List Block → Option (List KeptDecl)
  | [] => some []
  | b::bs => do
    let rest ← readUpperPrelude655 x bs
    if upperPreludeSideBlock655 x b then some rest
    else
      let d ← parseDecl629 b.text
      if d.emit = b.text then some (⟨b,d⟩::rest) else none

inductive UpperPreludeWritten655 (x : BoundRow655) : List Block → List KeptDecl → Prop where
  | nil : UpperPreludeWritten655 x [] []
  | skip {b bs ds} :
      upperPreludeSideBlock655 x b = true → UpperPreludeWritten655 x bs ds →
      UpperPreludeWritten655 x (b::bs) ds
  | keep {b bs d ds} :
      upperPreludeSideBlock655 x b = false → parseDecl629 b.text = some d → d.emit = b.text →
      UpperPreludeWritten655 x bs ds → UpperPreludeWritten655 x (b::bs) (⟨b,d⟩::ds)

theorem upper_prelude_exact655 (x : BoundRow655) (bs : List Block) (ds : List KeptDecl) :
    readUpperPrelude655 x bs = some ds ↔ UpperPreludeWritten655 x bs ds := by
  constructor
  · intro h
    induction bs generalizing ds with
    | nil =>
      cases Option.some.inj h
      exact .nil
    | cons b bs ih =>
      unfold readUpperPrelude655 at h
      obtain ⟨tail,tr,rest⟩ := Option.bind_eq_some_iff.mp h
      cases hs : upperPreludeSideBlock655 x b with
      | true =>
        rw [hs] at rest
        cases Option.some.inj rest
        exact .skip hs (ih _ tr)
      | false =>
        rw [hs] at rest
        simp only [Bool.false_eq_true,ite_false] at rest
        obtain ⟨d,rd,eq⟩ := Option.bind_eq_some_iff.mp rest
        split at eq
        · rename_i spell
          cases Option.some.inj eq
          exact .keep hs rd spell (ih _ tr)
        · contradiction
  · intro h
    induction h with
    | nil => rfl
    | skip eq _ ih => simp [readUpperPrelude655,eq,ih]
    | keep eq rd spell _ ih => simp [readUpperPrelude655,eq,rd,spell,ih]

/-- The inherited structure has a consumer field even if the proof is
strictly about production. Both operations below ignore that field,
so the upper application does not furnish a synthetic recursive read. -/
theorem producer_projection_ignores_consumer655 (ds : List Decl629) (r : I121.Rec)
    (p : Call) (a b : I121.DemandCall) :
    projectionAt ⟨ds,r,p,a⟩ = projectionAt ⟨ds,r,p,b⟩ := rfl

theorem upper_producer_ignores_consumer655 (ds : List Decl629) (r : I121.Rec)
    (p : Call) (a b : I121.DemandCall) (site : ProjectionAt) :
    produce ⟨ds,r,p,a⟩ site = produce ⟨ds,r,p,b⟩ site := rfl

def producerView655 (t : UpperTerminal655) (s : WrittenReleaseStub) (ds : List KeptDecl) : Source :=
  ⟨ds.map (·.decl),s.recurse,s.release,⟨t.parts.binding,s.recurse.name,t.parts.argument,t.parts.method⟩⟩

structure UpperProducer655 where
  lexical : List KeptDecl
  source : Source
  projection : ProjectionAt
  release : GroundRelease
  deriving DecidableEq, Repr

def ProducerAnnotation655 (f : Source) (g : GroundRelease) : Prop :=
  ∃ j tag, EnumWritten f f.recursion.annotation tag j ∧
    ∃ w, g.base.writes.getLast? = some w ∧ w.value = j

def checkProducerAnnotation655 (f : Source) (g : GroundRelease) : Bool :=
  (getEnum f f.recursion.annotation).any (fun (j,_) =>
    g.base.writes.getLast?.any (fun w => w.value == j))

theorem producer_annotation_exact655 (f : Source) (g : GroundRelease) :
    checkProducerAnnotation655 f g = true ↔ ProducerAnnotation655 f g := by
  constructor
  · intro h
    cases got : getEnum f f.recursion.annotation with
    | none => simp [checkProducerAnnotation655,got] at h
    | some p =>
      obtain ⟨j,tag⟩ := p
      refine ⟨j,tag,(enum_lookup_iff _ _ _ _).mp got,?_⟩
      cases last : g.base.writes.getLast? with
      | none => simp [checkProducerAnnotation655,got,last] at h
      | some w =>
        exact ⟨w,rfl,by simpa [checkProducerAnnotation655,got,last] using h⟩
  · rintro ⟨j,tag,enum,w,wr,value⟩
    simp [checkProducerAnnotation655,(enum_lookup_iff _ _ _ _).mpr enum,wr,value]

def readUpperProducer655 (e : ReadEntry) (t : UpperTerminal655) (x : BoundRow655) :
    Option UpperProducer655 := do
  let stub ← readReleaseStub e
  let ds ← readUpperPrelude655 x (prefixBeforeRelease e)
  let f := producerView655 t stub ds
  let p ← projectionAt f
  let g ← produce f p
  if p.owner = g.base.root ∧ checkProducerAnnotation655 f g = true then some ⟨ds,f,p,g⟩
  else none

def UpperProducerWritten655 (e : ReadEntry) (t : UpperTerminal655) (x : BoundRow655)
    (a : UpperProducer655) : Prop :=
  (∃ stub, ReleaseStubWritten e stub ∧ a.source = producerView655 t stub a.lexical) ∧
  UpperPreludeWritten655 x (prefixBeforeRelease e) a.lexical ∧
  ProjectionWritten a.source a.projection ∧ a.projection.owner = a.release.base.root ∧
  ProducerAnnotation655 a.source a.release ∧
  ∃ p, ProducerWritten a.source a.projection p ∧ ExactRelease a.source p a.release

theorem upper_producer_exact655 (e : ReadEntry) (t : UpperTerminal655) (x : BoundRow655)
    (a : UpperProducer655) :
    readUpperProducer655 e t x = some a ↔ UpperProducerWritten655 e t x a := by
  constructor
  · intro rd
    simp only [readUpperProducer655,Option.bind_eq_bind,Option.bind_eq_some_iff] at rd
    obtain ⟨s,sr,ds,dr,p,pr,g,gr,rest⟩ := rd
    split at rest
    · rename_i checked
      cases Option.some.inj rest
      exact ⟨⟨s,(release_stub_exact _ _).mp sr,rfl⟩,(upper_prelude_exact655 _ _ _).mp dr,
        (projection_lookup_iff _ _).mp pr,checked.1,(producer_annotation_exact655 _ _).mp checked.2,
        actual_producer_has_origin gr⟩
    · contradiction
  · rintro ⟨⟨s,sr,src⟩,all,proj,owner,annotation,⟨p,pw,exactR⟩⟩
    have rs := (release_stub_exact _ _).mpr sr
    have rl := (upper_prelude_exact655 _ _ _).mpr all
    have pp := (projection_lookup_iff _ _).mpr proj
    obtain ⟨g,gg,eg⟩ := authored_producer_replays pw
    have same := original_release_unique _ _ _ _ eg exactR
    have read := same ▸ gg
    have an := (producer_annotation_exact655 _ _).mpr annotation
    cases a
    dsimp only at src rl pp read owner an
    simp [readUpperProducer655,rs,rl,← src,pp,read,owner,an]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655
