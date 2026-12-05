import Yulang.GeneralDeclarativeI65I74SurfaceA2I134Typed653

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653

theorem original_tape_unique (f : Source) (req : Request) (a b : List Seat)
    (ha : TapeWritten f req a) (hb : TapeWritten f req b) : a = b := by
  have nd (z : List Seat) (h : TapeWritten f req z) : z.Nodup := by
    change z.Pairwise (fun x y : Seat => x ≠ y)
    apply h.1.imp
    intro x y lt eq
    subst y
    exact (Nat.lt_irrefl x.owner) lt
  have perm := (List.perm_ext_iff_of_nodup (nd _ ha) (nd _ hb)).mpr
    (fun s => ⟨fun m => hb.2.2 s (ha.2.1 s m),fun m => ha.2.2 s (hb.2.1 s m)⟩)
  exact List.Perm.eq_of_pairwise
    (fun a b _ _ ab ba => False.elim ((Nat.lt_asymm ab) ba)) ha.1 hb.1 perm

theorem original_child_unique (f : Source) (n : String) (w : Scope)
    (x : Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.LeafOrigin) (a b : GroundChild)
    (ha : ExactChild f n w x a) (hb : ExactChild f n w x b) : a = b := by
  have tape := original_tape_unique _ _ _ _ ha.2.2.1 hb.2.2.1
  cases a; cases b
  simp_all [ExactChild]

theorem original_release_unique (f : Source) (x : ProducerOrigin)
    (a b : GroundRelease) (ha : ExactRelease f x a) (hb : ExactRelease f x b) : a = b := by
  have rootTape := original_tape_unique _ _ _ _ ha.2.2.2.2.1 hb.2.2.2.2.1
  have l := original_child_unique _ _ _ _ _ _ ha.2.2.2.2.2.1 hb.2.2.2.2.2.1
  have r := original_child_unique _ _ _ _ _ _ ha.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.1
  cases a with
  | mk base al ar aa aw =>
    cases b with
    | mk base' bl br bb bw =>
      cases base; cases base'
      simp_all [ExactRelease]

theorem original_release_read_unique (f : Source) (x : ProducerOrigin)
    (a b : I121.FreshRead) (ha : ExactRead f x a) (hb : ExactRead f x b) : a = b := by
  cases a; cases b
  simp_all [ExactRead]

theorem original_fresh_graph_unique (f : Source) (a b : I121.FreshGraph)
    (ha : ExactFreshGraph f a) (hb : ExactFreshGraph f b) : a = b := by
  cases a; cases b
  simp_all [ExactFreshGraph,I121.ExactGraph]

/-- Independent authored source prelude characterization, both for
verification and synthesis of the exact original-program producer packet.
It strengthens the original typed plain slice but does not widen its
consumer scope or assert the I-134 outer theorem. -/
theorem original_prelude_exact (files : List OriginalFile) (q : OriginalOccurrence)
    (out : PreludePacket) :
    runPrelude files q = some out ↔ PreludeOriginWritten files q out := by
  constructor
  · exact original_prelude_sound files q out
  · rintro ⟨e,a,stub,c,n,entry,ingress,releaseStub,call,lex,source,rec,projection,
      x,produceWritten,release,typed,read,graph⟩
    have er := (direct_entry_exact _ _ _).mpr entry
    have ar := (source_ingress_exact _ _ _).mpr ingress
    have sr := (release_stub_exact _ _).mpr releaseStub
    have names := (original_rec_names_exact _ _ _).mpr call
    have prep := (prelude_exact _ _ _).mpr lex
    have recRun : I121.checkRecUse (recView out.source) = true := by simp [I121.checkRecUse,rec]
    have pRun := (projection_lookup_iff _ _).mpr projection
    obtain ⟨b,br,issued⟩ := authored_producer_replays produceWritten
    have same := original_release_unique _ _ _ _ issued release
    have readEq := original_release_read_unique _ _ _ _ (expected_read_exact out.source x) read
    have readRun : Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.read
        out.source out.release = some out.read := by
      rw [read_shape produceWritten release]
      simp only [typed,ite_true,readEq]
    have r1 : out.read.round = 1 := read.2.2.2.2
    obtain ⟨g,gr,hg⟩ := composed_fresh_graph_exact out.source out.read r1
    have gEq := original_fresh_graph_unique _ _ _ hg graph
    unfold runPrelude
    simp only [er,ar,sr,names,prep,Option.bind_eq_bind,Option.bind_some]
    rw [← source]
    simp only [recRun,Bool.not_true,Bool.false_eq_true,ite_false,pRun,same ▸ br,readRun,gEq ▸ gr,
      Option.bind_some]
    exact congrArg some (by cases out; rfl)

theorem typed_plain_exact (files : List OriginalFile) (q : OriginalOccurrence)
    (p : TypedPlainPacket) : runTypedPlain files q = some p ↔ TypedPlainWritten files q p := by
  constructor
  · exact typed_plain_source files q p
  · rintro ⟨direct,prelude,agree,parent,left,right,lh,rh⟩
    simp only [runTypedPlain,(direct_result_exact _ _ _).mpr direct,
      (original_prelude_exact _ _ _).mpr prelude,Option.bind_eq_bind,Option.bind_some,
      agree,ite_true,parent,left,right,lh,rh]
    exact congrArg some (by cases p; rfl)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
