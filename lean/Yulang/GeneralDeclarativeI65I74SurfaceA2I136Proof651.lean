import Yulang.GeneralDeclarativeI65I74SurfaceA2I136Goal651
import Yulang.GeneralDeclarativeI65I74SurfaceA2I133Proof650

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I136
open I125Upper643

private theorem option_any_written (o : Option α) (pred : α → Bool) :
    o.any pred = true ↔ ∃ a, o = some a ∧ pred a = true := by
  cases o <;> simp [Option.any]

theorem receiver_exact (s : String) :
    canonicalReceiver s = true ↔ ReceiverWritten s := by
  simp only [canonicalReceiver, canonicalPart, ReceiverWritten, Bool.or_eq_true,
    option_any_written, beq_iff_eq, or_assoc]

theorem consumer_line_exact (s : String) :
    readsConsumerLine s = true ↔ ConsumerLineWritten s := by
  simp only [readsConsumerLine, option_any_written, ConsumerLineWritten]
  constructor
  · rintro ⟨⟨binding,recv,meth,arg⟩,h,k⟩
    simp only [Bool.and_eq_true, beq_iff_eq, receiver_exact] at k
    exact ⟨binding,recv,meth,arg,h,k⟩
  · rintro ⟨binding,recv,meth,arg,h,eq,rx⟩
    exact ⟨(binding,recv,meth,arg),h,
      by simp only [Bool.and_eq_true, beq_iff_eq, receiver_exact, eq, rx, and_self]⟩

theorem occurrence_exact (files : List OriginalFile) (site : FileSite) :
    readOccurrence files site = true ↔ OccurrenceWritten files site := by
  unfold readOccurrence OccurrenceWritten WindowInOriginal
  cases hs : files.filter (fun f => f.path == site.path) with
  | nil => simp
  | cons f rest =>
    cases rest with
    | cons g gs => simp
    | nil =>
      change (if site.lo < site.hi ∧ site.hi ≤ f.bytes.size then
        (String.fromUTF8? (f.bytes.extract site.lo site.hi)).any (fun line =>
          decide (line.toUTF8 = f.bytes.extract site.lo site.hi) && readsConsumerLine line)
        else false) = true ↔ _
      by_cases h : site.lo < site.hi ∧ site.hi ≤ f.bytes.size
      · rw [ite_eq_left h]
        simp only [option_any_written,Bool.and_eq_true,decide_eq_true_eq,consumer_line_exact]
        constructor
        · rintro ⟨line,decoded,same,lineRead⟩
          refine ⟨line,⟨f,rfl,h.1,h.2,same.symm⟩,?_,lineRead⟩
          rw [same]
          exact decoded
        · rintro ⟨line,⟨g,eq,_,_,bytes⟩,round,lineRead⟩
          have e : f = g := (List.cons.inj eq).1
          subst g
          exact ⟨line,by rw [bytes]; exact round,bytes.symm,lineRead⟩
      · rw [ite_eq_right h]
        constructor
        · intro bad
          contradiction
        · rintro ⟨line,⟨g,eq,lo,hi,_⟩,_,_⟩
          have e : f = g := (List.cons.inj eq).1
          subst g
          exact False.elim (h ⟨lo,hi⟩)

theorem check651_resolved_iff (files : List OriginalFile) (q : OriginalOccurrence) (a : Pilot648) :
    checkPilot651 files q (.resolved a) = true ↔ checkPilot650 files q (.resolved a) = true := by
  cases h : runPilot650 files q with
  | none => simp [checkPilot651,runPilot651,checkPilot650,h]
  | some old =>
    cases old with
    | resolved x => simp [checkPilot651,runPilot651,checkPilot650,h]
    | staticRejected ds =>
      by_cases g : occurrenceGuard files q = true <;>
        simp [checkPilot651,runPilot651,checkPilot650,h,g]

theorem check651_diagnostic_iff (files : List OriginalFile) (q : OriginalOccurrence)
    (ds : List MethodFault) :
    checkPilot651 files q (.staticRejected ds) = true ↔
      checkPilot650 files q (.staticRejected ds) = true ∧ occurrenceGuard files q = true := by
  cases h : runPilot650 files q with
  | none => simp [checkPilot651,runPilot651,checkPilot650,h]
  | some old =>
    cases old with
    | resolved x => simp [checkPilot651,runPilot651,checkPilot650,h]
    | staticRejected d =>
      by_cases g : occurrenceGuard files q = true <;>
        simp [checkPilot651,runPilot651,checkPilot650,h,g]

theorem guard_exact (files : List OriginalFile) (q : OriginalOccurrence) (p : PackedEntry)
    (h : LexicalPackWritten files q p) :
    occurrenceGuard files q = true ↔ OccurrenceWritten files p.call := by
  simp [occurrenceGuard,(lexical_pack_exact _ _ _).mpr h,Option.any,occurrence_exact]

private theorem same_written {files : List OriginalFile} {q : OriginalOccurrence}
    {p p' : PackedEntry} {s s' : LoadedMethods}
    (h : StaticWritten files q p s) (j : StaticWritten files q p' s') :
    p = p' ∧ s = s' := by
  have e := Option.some.inj (((lexical_pack_exact files q p).mpr h.1).symm.trans
    ((lexical_pack_exact files q p').mpr j.1))
  subst p'
  exact ⟨rfl,Option.some.inj (((read_loaded_methods_exact p s).mpr h.2.1).symm.trans
    ((read_loaded_methods_exact p s').mpr j.2.1))⟩

theorem reverse651 (files : List OriginalFile) (q : OriginalOccurrence) (out : Pilot650)
    (checked : checkPilot651 files q out = true) : ResultWritten651 files q out := by
  cases out with
  | resolved a =>
    exact check650_reverse files q (.resolved a)
      ((check651_resolved_iff files q a).mp checked)
  | staticRejected ds =>
    obtain ⟨old,gate⟩ := (check651_diagnostic_iff files q ds).mp checked
    obtain ⟨p,s,src,ne,mem,windows⟩ := check650_reverse files q (.staticRejected ds) old
    exact ⟨p,s,src,(guard_exact files q p src.1).mp gate,ne,mem,windows⟩

theorem scoped_diagnostic_occurrence_holds651 : ScopedDiagnosticOccurrenceI136651 := by
  intro files q
  refine ⟨?_,reverse651 files q⟩
  intro p s hs
  constructor
  · intro domain
    have oldDomain : CleanSourceWritten p ∨ ∃ d, MethodFaultWritten s d := by
      rcases domain with ⟨cl,_⟩ | ⟨_,fault⟩
      · exact Or.inl cl
      · exact Or.inr fault
    obtain ⟨out,result,checked⟩ :=
      ((scoped_loaded_method_static_holds650 files q).1 p s hs).mp oldDomain
    cases out with
    | resolved a =>
      exact ⟨.resolved a,result,(check651_resolved_iff files q a).mpr checked⟩
    | staticRejected ds =>
      obtain ⟨p',s',src,ne,mem,windows⟩ := result
      obtain ⟨rfl,rfl⟩ := same_written hs src
      cases ds with
      | nil => contradiction
      | cons d ds =>
        have fault : MethodFaultWritten s d := (mem d).mp (by simp)
        have occ : OccurrenceWritten files p.call := by
          rcases domain with ⟨_,noFault⟩ | ⟨occ,_⟩
          · exact False.elim (noFault d fault)
          · exact occ
        exact ⟨.staticRejected (d::ds),⟨p,s,src,occ,ne,mem,windows⟩,
          (check651_diagnostic_iff files q (d::ds)).mpr
            ⟨checked,(guard_exact files q p hs.1).mpr occ⟩⟩
  · rintro ⟨out,result,_⟩
    cases out with
    | resolved a =>
      obtain ⟨p',s',src,_,_,old,nofault,static,authored,_,_⟩ := result
      obtain ⟨rfl,rfl⟩ := same_written hs old
      exact Or.inl ⟨⟨static,src,authored⟩,nofault⟩
    | staticRejected ds =>
      obtain ⟨p',s',src,occ,ne,mem,_⟩ := result
      obtain ⟨rfl,rfl⟩ := same_written hs src
      cases ds with
      | nil => contradiction
      | cons d ds => exact Or.inr ⟨occ,d,(mem d).mp (by simp)⟩

theorem input_only_iff651 (files : List OriginalFile) (q : OriginalOccurrence) :
    (∃ p s, StaticWritten files q p s ∧
      ((CleanSourceWritten651 p ∧ ∀ d, ¬ MethodFaultWritten s d) ∨
       (OccurrenceWritten files p.call ∧ ∃ d, MethodFaultWritten s d))) ↔
    ∃ out, ResultWritten651 files q out ∧ checkPilot651 files q out = true := by
  constructor
  · rintro ⟨p,s,h,dom⟩
    exact ((scoped_diagnostic_occurrence_holds651 files q).1 p s h).mp dom
  · rintro ⟨out,result,checked⟩
    have got : ∃ p s, StaticWritten files q p s := by
      cases out with
      | staticRejected ds =>
        obtain ⟨p,s,src,_⟩ := result
        exact ⟨p,s,src⟩
      | resolved a =>
        obtain ⟨p,s,_,_,_,src,_⟩ := result
        exact ⟨p,s,src⟩
    obtain ⟨p,s,h⟩ := got
    exact ⟨p,s,h,((scoped_diagnostic_occurrence_holds651 files q).1 p s h).mpr
      ⟨out,result,checked⟩⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I136
