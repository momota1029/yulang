import Yulang.GeneralDeclarativeI65I74SurfaceA2I125KnownGoal643
import Yulang.GeneralDeclarativeI65I74SurfaceA2I125UpperRoundtrip643

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125Upper643

set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

private theorem decoded_authored_prelude {bs : ByteArray} {f : Source2}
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

private theorem authored_fresh_readings {f : Source2} {p : ProjectionAt} {x : RawProducer}
    (h : RawProducerWritten f.shadow p x) : FreshReadings643 f := by
  obtain ⟨z,_,_⟩ := rawProducer_constructs_legacy h
  intro n
  exact repaired_principal_readings_agree f.shadow (expectedRead f.shadow z) rfl n

private theorem recognized_upper_acceptance {bytes : ByteArray} {d : UpperDoc} {q : Nat}
    {c : UpperReport} {w : UpperWire}
    (d' : readUpperDoc bytes = some d) (r : runUpperFor d q = some (c,w)) :
    checkKnown643 bytes q (.first c) (.first w) = true := by
  simp [checkKnown643,runKnown643,d',r]

private theorem role_acceptance_under_written_absence {bytes : ByteArray} {q : Nat} {f : Source2}
    {c : Report635} {w : Wire635}
    (d : readUpperDoc bytes = none) (can : decodeTrial bytes = some f)
    (no : NoCoreUpper f) (r : run635 f q = some (c,w)) :
    checkKnown643 bytes q (.second c) (.second w) = true := by
  simp [checkKnown643,runKnown643,d,can,(ordinary_old_upper_absence f).mpr no,r]

theorem scoped_method_forward643 (bytes : ByteArray) (q : Nat)
    (src : MethodSource643) (h : ScopedMethodWritten643 bytes q src) :
    ∃ c w, MethodAnswerWritten643 bytes q src c w ∧ checkKnown643 bytes q c w = true := by
  cases src with
  | first d f p x =>
    obtain ⟨same,lex,member,eq,can,raw⟩ := h
    have d' := read_upper_doc_written same lex
    have core := decoded_authored_prelude can raw.decls
    obtain ⟨w,ran,ex⟩ := upper_core_runs d f p x member raw core
    subst q
    exact ⟨.first (tellUpper d _),.first w,⟨rfl,same ▸ ex,authored_fresh_readings raw.producer⟩,
      recognized_upper_acceptance d' ran⟩
  | second f p x l r =>
    obtain ⟨can,no,auth⟩ := h
    obtain ⟨c,w,answer,ran⟩ := written_source_runs635 auth
    have core := written_decoder635 can auth
    have ranAt : run635 f q = some (c,w) := can.2.1 ▸ ran
    have raw635 : check635 bytes q c w = true := by simp [check635,core,ranAt]
    have phys : RoleWireModelWritten643 f l r w :=
      written_and_physical_i127_holds640.2 bytes q c w raw635 f p x l r can auth
    exact ⟨.second c,.second w,⟨answer,phys,authored_fresh_readings auth.2.1⟩,
      role_acceptance_under_written_absence (old_canonical_forms_are_not_upper can) core no ranAt⟩

private theorem accepted_tags_agree {bytes : ByteArray} {q : Nat} {c : MethodReport} {w : MethodWire}
    (h : runKnown643 bytes q = some (c,w)) :
    (∃ r s, c = .first r ∧ w = .first s) ∨ (∃ r s, c = .second r ∧ w = .second s) := by
  unfold runKnown643 at h
  cases e : readUpperDoc bytes with
  | some d =>
    rw [e] at h
    cases t : runUpperFor d q with
    | none => simp [t] at h
    | some pair =>
      obtain ⟨c',w'⟩ := pair
      have args : MethodReport.first c' = c ∧ MethodWire.first w' = w := by
        simpa [t] using h
      exact Or.inl ⟨c',w',args.1.symm,args.2.symm⟩
  | none =>
    rw [e] at h
    obtain ⟨f,_,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · contradiction
    obtain ⟨⟨r,s⟩,_,e⟩ := Option.bind_eq_some_iff.mp h
    have args := Prod.mk.inj (Option.some.inj e)
    exact Or.inr ⟨r,s,args.1.symm,args.2.symm⟩

theorem scoped_method_reverse643 (bytes : ByteArray) (q : Nat)
    (c : MethodReport) (w : MethodWire) (ok : checkKnown643 bytes q c w = true) :
    ∃ src, ScopedMethodWritten643 bytes q src ∧ MethodAnswerWritten643 bytes q src c w := by
  rcases accepted_tags_agree (of_decide_eq_true ok) with ⟨upperRep,upperWire,rfl,rfl⟩ | ⟨roleRep,roleWire,rfl,rfl⟩
  · have h := accepted_upper_replay ok
    obtain ⟨d,parsed,ran⟩ := Option.bind_eq_some_iff.mp (of_decide_eq_true h)
    obtain ⟨f,p,x,atCall,can,raw,rep,ret⟩ := upper_core_recovers parsed ran
    obtain ⟨lex,same⟩ := read_upper_lexical_exact parsed
    -- Recover the own-member test on exactly the parsed d, not on an
    -- arbitrary upper witness with coincident spelling.
    have own : ownUpperMember d = true := by
      unfold runUpperFor at ran
      cases test : ownUpperMember d <;> simp [test] at *
    exact ⟨.first d f p x,⟨same,lex,(own_member_exact d).mp own,atCall,can,raw⟩,
      ⟨rep,ret,authored_fresh_readings raw.producer⟩⟩
  · obtain ⟨_,f,dec,no,ran⟩ := accepted_role_replay_only_after_upper_absence ok
    obtain ⟨atCall,p,x,l,r,auth,ans,_,_⟩ := replay_recovers_written635 ran
    have can : CanonicalMulti bytes q f := atCall ▸ decoded_trial_source_is_canonical633 dec
    have raw635 : check635 bytes q roleRep roleWire = true := by simp [check635,dec,ran]
    have phys : RoleWireModelWritten643 f l r roleWire :=
      written_and_physical_i127_holds640.2 bytes q roleRep roleWire raw635 f p x l r can auth
    exact ⟨.second f p x l r,⟨can,no,auth⟩,⟨ans,phys,authored_fresh_readings auth.2.1⟩⟩

theorem scoped_known_method_priority_holds643 : ScopedKnownMethodPriorityI125643 := by
  intro bytes q
  exact ⟨scoped_method_forward643 bytes q,scoped_method_reverse643 bytes q⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125Upper643
