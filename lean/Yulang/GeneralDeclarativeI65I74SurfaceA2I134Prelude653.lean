import Yulang.GeneralDeclarativeI65I74SurfaceA2I134Where653

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653

structure KeptDecl where
  original : Block
  decl : Decl629
  deriving DecidableEq, Repr

def rowPreludeBlock (a : ArgumentRead) (b : Block) : Bool :=
  b.origin.row == a.declarationSite.row || b.origin.row == a.callbackSite.row ||
    b.origin.row == a.constructorSite.row ||
    (readAct b.text).isSome || (declaresMulti b.text && (readEntryRole b.text).isSome)

/-- No replacement enum, no declaration with a fake second kind. Retain
only exact legacy declarations; every skipped block is accounted for by
the known row source or a recognized separate binary role. -/
def readPrelude (a : ArgumentRead) : List Block → Option (List KeptDecl)
  | [] => some []
  | b::bs => do
    let tail ← readPrelude a bs
    if rowPreludeBlock a b then some tail
    else
      let d ← parseDecl629 b.text
      if d.emit = b.text then some (⟨b,d⟩::tail) else none

inductive PreludeWritten (a : ArgumentRead) : List Block → List KeptDecl → Prop where
  | nil : PreludeWritten a [] []
  | skip {b bs ks} : rowPreludeBlock a b = true → PreludeWritten a bs ks → PreludeWritten a (b::bs) ks
  | keep {b bs d ks} : rowPreludeBlock a b = false → parseDecl629 b.text = some d → d.emit = b.text →
      PreludeWritten a bs ks → PreludeWritten a (b::bs) (⟨b,d⟩::ks)

theorem prelude_exact (a : ArgumentRead) (bs : List Block) (ks : List KeptDecl) :
    readPrelude a bs = some ks ↔ PreludeWritten a bs ks := by
  constructor
  · intro got
    induction bs generalizing ks with
    | nil =>
      cases Option.some.inj got
      exact .nil
    | cons b bs ih =>
      unfold readPrelude at got
      obtain ⟨tail,ht,rest⟩ := Option.bind_eq_some_iff.mp got
      cases which : rowPreludeBlock a b with
      | true =>
        rw [which] at rest
        have eq : tail = ks := Option.some.inj rest
        cases eq
        exact .skip which (ih _ ht)
      | false =>
        rw [which] at rest
        simp only [Bool.false_eq_true,ite_false] at rest
        obtain ⟨d,hd,endResult⟩ := Option.bind_eq_some_iff.mp rest
        split at endResult
        · rename_i spelling
          cases Option.some.inj endResult
          exact .keep which hd spelling (ih _ ht)
        · contradiction
  · intro authored
    induction authored with
    | nil => rfl
    | skip row _ ih => simp [readPrelude,row,ih]
    | keep row rd spell _ ih => simp [readPrelude,row,rd,spell,ih]

def prefixBeforeRelease (e : ReadEntry) : List Block := e.core.dropLast.dropLast

def readRecNames (x : WrittenArg) : Option (String × String) :=
  match x with
  | .atom .. => none
  | .direct c n | .listed c n | .record _ c n => some (c,n)

structure PreludePacket where
  lexical : List KeptDecl
  source : Source
  projection : ProjectionAt
  release : GroundRelease
  read : I121.FreshRead
  graph : I121.FreshGraph
  deriving DecidableEq, Repr

/-- Reuse the certified I-123 producer/read, this time from the exact
entry prelude, without substituting an enum into the actual second
argument. Internal row offsets remain normalized; keep the original
declaration origins separately. This direct prelude scope does not
implement imported producer enums. -/
def runPrelude (files : List OriginalFile) (q : OriginalOccurrence) : Option PreludePacket := do
  let e ← readEntry files q.path
  let inp ← guardedInput files q
  let body ← readReleaseStub e
  let (c,n) ← readRecNames inp.argument.call.receiver
  let written ← readPrelude inp.argument (prefixBeforeRelease e)
  let s : Source := ⟨written.map (·.decl),body.recurse,body.release,
    ⟨inp.argument.call.binding,c,n,inp.argument.call.method⟩⟩
  if !(I121.checkRecUse (recView s)) then none else
    let p ← projectionAt s
    let b ← produce s p
    let r ← Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.read s b
    let g ← fresh s r
    return ⟨written,s,p,b,r,g⟩
/-- The inherited producer is replayed on retained actual declarations,
with every omission classified and the actual file/call still named.
This relation keeps original blocks as evidence; regular solver offsets
are those of the old internally normalized source. -/
def PreludeOriginWritten (files : List OriginalFile) (q : OriginalOccurrence)
    (out : PreludePacket) : Prop :=
  ∃ (e : ReadEntry) (a : InputRead) (stub : WrittenReleaseStub) (c n : String),
    EntryReadWritten files q.path e ∧ SourceIngress files q a ∧ ReleaseStubWritten e stub ∧
    (a.argument.call.receiver = .direct c n ∨ a.argument.call.receiver = .listed c n ∨
      ∃ l, a.argument.call.receiver = .record l c n) ∧
    PreludeWritten a.argument (prefixBeforeRelease e) out.lexical ∧
    out.source = ⟨out.lexical.map (·.decl),stub.recurse,stub.release,⟨a.argument.call.binding,c,n,a.argument.call.method⟩⟩ ∧
    I121.WrittenRecUse (recView out.source) ∧ ProjectionWritten out.source out.projection ∧
    ∃ x, ProducerWritten out.source out.projection x ∧ ExactRelease out.source x out.release ∧
      out.source.recursion.annotation = x.outputName ∧ ExactRead out.source x out.read ∧
      ExactFreshGraph out.source out.graph

theorem original_rec_names_exact (a : WrittenArg) (c n : String) :
    readRecNames a = some (c,n) ↔
      a = .direct c n ∨ a = .listed c n ∨ ∃ l,a = .record l c n := by
  cases a <;> simp [readRecNames]

theorem original_prelude_sound (files : List OriginalFile) (q : OriginalOccurrence)
    (out : PreludePacket) (run : runPrelude files q = some out) :
    PreludeOriginWritten files q out := by
  unfold runPrelude at run
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at run
  obtain ⟨e,entry,a,ingress,stub,readStub,⟨c,n⟩,names,k,pre,rest⟩ := run
  have ready := (original_rec_names_exact _ _ _).mp names
  split at rest
  · contradiction
  · rename_i notFailed
    simp only [Option.bind_eq_some_iff] at rest
    obtain ⟨p,proj,b,produced,y,readBack,g,graph,fixed⟩ := rest
    cases Option.some.inj fixed
    let s : Source := ⟨k.map (·.decl),stub.recurse,stub.release,
      ⟨a.argument.call.binding,c,n,a.argument.call.method⟩⟩
    have authoredRec : I121.WrittenRecUse (recView s) := by
      change ¬ (!I121.checkRecUse (recView s)) = true at notFailed
      have test : I121.checkRecUse (recView s) = true := by
        cases hb : I121.checkRecUse (recView s) <;> simp_all only [Bool.not_false,not_true_eq_false]
      exact (show I121.checkRecUse (recView s) = true ↔ I121.WrittenRecUse (recView s) by simp [I121.checkRecUse]).mp test
    obtain ⟨x,producer,release⟩ := actual_producer_has_origin produced
    have shape := read_shape producer release
    have typed : s.recursion.annotation = x.outputName := by
      change Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.read s b = some y at readBack
      by_cases t : s.recursion.annotation = x.outputName
      · exact t
      · rw [shape] at readBack
        split at readBack
        · rename_i yes
          exact False.elim (t yes)
        · contradiction
    have hRead : expectedRead s x = y := by
      change Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.read s b = some y at readBack
      rw [shape] at readBack
      simp only [show stub.recurse.annotation = x.outputName from typed,ite_true] at readBack
      exact Option.some.inj readBack
    refine ⟨e,a,stub,c,n,(direct_entry_exact _ _ _).mp entry,(source_ingress_exact _ _ _).mp ingress,
      (release_stub_exact _ _).mp readStub,ready,(prelude_exact _ _ _).mp pre,rfl,authoredRec,
      (projection_lookup_iff _ _).mp proj,x,producer,release,typed,hRead ▸ expected_read_exact s x,?_⟩
    obtain ⟨g',same,written⟩ := composed_fresh_graph_exact s y (by rw [←hRead]; rfl)
    exact Option.some.inj (same.symm.trans graph) ▸ written

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
