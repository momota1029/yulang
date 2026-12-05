import Yulang.GeneralDeclarativeI65I74SurfaceA2I130Leaf645
import Yulang.GeneralDeclarativeI65I74SurfaceA2I130Read645

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125Upper643

theorem decoded_authored_prelude645 {bs : ByteArray} {f : Source2}
    (can : CanonicalMulti bs f.consumerRow f) (decl : WrittenDecls635 f) :
    decodeTrial bs = some f := by
  apply decode_trial_canonical_exact632 can
  intro row h
  cases row with
  | legacy _ | role _ => trivial
  | impl d =>
    obtain ⟨i,sel⟩ := occurrence_from_mem633 h
    obtain ⟨_,_,_,len,_,_,wheres⟩ := decl i d sel
    refine ⟨?_,fun w m => raw_where_has_ordinary_input632 can (wheres w m)⟩
    intro empt
    simp [empt] at len

theorem authored_fresh_readings645 {f : Source2} {p : ProjectionAt} {x : RawProducer}
    (h : RawProducerWritten f.shadow p x) : FreshReadings643 f := by
  obtain ⟨z,_,_⟩ := rawProducer_constructs_legacy h
  intro n
  exact repaired_principal_readings_agree f.shadow (expectedRead f.shadow z) rfl n

theorem original_release_written645 {bytes : ByteArray} {d : UpperDoc} {f : Source2}
    {p : ProjectionAt} {x : RawProducer} {w : UpperWire}
    (same : bytes = d.emit.toUTF8) (l : d.Lex)
    (can : CanonicalMulti d.preludeOnlyText.toUTF8 f.consumerRow f)
    (raw : UpperCoreWritten d f p x) (ex : ExactUpperRetained bytes d f p x w) :
    ∃ z o, forgetProducer z = x ∧ ProducerWritten f.shadow p z ∧
      ExactRelease f.shadow z w.release ∧ ExactRead f.shadow z w.rawRead ∧
      readOriginalRelease645 bytes d f w = some o ∧
      RetainedOriginsWritten645 bytes d f z o ∧ o.readUse = w.originalUse := by
  obtain ⟨_,use,_,_,_,z,hz,wr,rel,rd,_⟩ := ex
  have pl : z.left.row < UpperDoc.legacyLength f := by
    have eq : z.left.row = x.left.row := congrArg (fun p : RawProducer => p.left.row) hz
    exact eq ▸ raw.prefixOwners.2.2.1
  have pr : z.right.row < UpperDoc.legacyLength f := by
    have eq : z.right.row = x.right.row := congrArg (fun p : RawProducer => p.right.row) hz
    exact eq ▸ raw.prefixOwners.2.2.2
  have wrCopy := wr
  have relCopy := rel
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,writtenL,writtenR,_,_,_⟩ := wr
  obtain ⟨_,_,_,_,_,relL,relR,_,_,_,_,_,_,_⟩ := rel
  obtain ⟨ol,gotL,lty,lbody⟩ := original_leaf_written645 l can pl writtenL relL
  obtain ⟨orr,gotR,rty,rbody⟩ := original_leaf_written645 l can pr writtenR relR
  obtain ⟨before,c,a,arg,room,seen⟩ := original_read_window645 l use
  subst bytes
  let o : OriginalReleaseRead645 := ⟨ol,orr,w.originalUse⟩
  refine ⟨z,o,hz,wrCopy,relCopy,rd,?_,⟨lty,lbody,rty,rbody,use⟩,rfl⟩
  simp only [readOriginalRelease645,gotL,gotR,arg,Option.bind_eq_bind,Option.bind_some,
    room,seen,decide_true,Bool.true_and,ite_true, o]

theorem upper_preflight_written645 {bytes : ByteArray} {q : Nat} {d : UpperDoc}
    {w : UpperWire} (parse : readUpperDoc bytes = some d)
    (pre : preflightUpper645 d q = some w) :
    ∃ f p x, SourceWritten645 bytes q (.first d f p x) ∧
      MethodAnswerWritten643 bytes q (.first d f p x) (.first (tellUpper d q)) (.first w) := by
  have al := producer_preflight_unchanged645 d q
  rw [pre,Option.map_some] at al
  obtain ⟨f,p,x,atCall,can,raw,_,ret⟩ := upper_core_recovers parse al.symm
  obtain ⟨lex,same⟩ := read_upper_lexical_exact parse
  have own : ownUpperMember d = true := by
    unfold preflightUpper645 at pre
    cases h : ownUpperMember d
    · simp [h] at pre
    · rfl
  have member := (own_member_exact d).mp own
  have scope := upper_scope_from_written_decls645 d f member (upper_request_original645 lex can) raw.decls
  exact ⟨f,p,x,⟨⟨same,lex,member,atCall,can,raw⟩,scope⟩,
    ⟨rfl,ret,authored_fresh_readings645 raw.producer⟩⟩

theorem upper_written_preflight645 {bytes : ByteArray} {q : Nat} {d : UpperDoc}
    {f : Source2} {p : ProjectionAt} {x : RawProducer}
    (h : SourceWritten645 bytes q (.first d f p x)) :
    ∃ w, readUpperDoc bytes = some d ∧ preflightUpper645 d q = some w ∧
      MethodAnswerWritten643 bytes q (.first d f p x) (.first (tellUpper d q)) (.first w) := by
  obtain ⟨same,lex,mem,eq,can,raw⟩ := h.1
  have de := decoded_authored_prelude645 can raw.decls
  obtain ⟨w,run,ret⟩ := upper_core_runs d f p x mem raw de
  subst q
  have hmap := (producer_preflight_unchanged645 d (f.consumerRow + d.form.rowShift)).trans run
  obtain ⟨u,up,re⟩ := Option.map_eq_some_iff.mp hmap
  have hu : u = w := (Prod.mk.inj re).2
  exact ⟨w,read_upper_doc_written same lex,hu ▸ up,
    ⟨rfl,same ▸ ret,authored_fresh_readings645 raw.producer⟩⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125Upper643
