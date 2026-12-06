import Yulang.I137C661Ordered

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I137661

private theorem static_same {files : List OriginalFile} {q : OriginalOccurrence}
    {p p' : PackedEntry} {s s' : LoadedMethods}
    (h : StaticWritten files q p s) (j : StaticWritten files q p' s') :
    p = p' ∧ s = s' := by
  have hp := Option.some.inj (((lexical_pack_exact _ _ _).mpr h.1).symm.trans
    ((lexical_pack_exact _ _ _).mpr j.1))
  subst p'
  exact ⟨rfl,Option.some.inj (((read_loaded_methods_exact _ _).mpr h.2.1).symm.trans
    ((read_loaded_methods_exact _ _).mpr j.2.1))⟩

/-- Candidate diagnostic judgment for the explicitly scoped C661 grammar.
The antecedent is the original input, not a prepared list of declarations
or an externally supplied site. No final I-137 claim is frozen here. -/
def DiagnosticWritten (files : List OriginalFile) (q : OriginalOccurrence)
    (ds : List MethodFault) : Prop :=
  ∃ p s, StaticWritten files q p s ∧ AtWritten files p.call ∧
    ds ≠ [] ∧ OrderedFaultsWritten s ds ∧ (∀ d ∈ ds, FaultWindowsWritten files d)

theorem diagnostic_written_iff (files : List OriginalFile) (q : OriginalOccurrence)
    (ds : List MethodFault) :
    checkPilot661 files q (.staticRejected ds) = true ↔ DiagnosticWritten files q ds := by
  constructor
  · intro h
    obtain ⟨old,⟨p,pack,atCall⟩⟩ := (diagnostic_iff _ _ _).mp h
    obtain ⟨ne,scan⟩ := (check650_diagnostic_iff _ _ _).mp old
    obtain ⟨p',s,st,order⟩ := (original_order_exact _ _ _).mp scan
    have same := Option.some.inj (((lexical_pack_exact _ _ _).mpr pack).symm.trans
      ((lexical_pack_exact _ _ _).mpr st.1))
    subst p'
    have methodFault := (faults_sound_complete _ _ ((ordered_exact _ _).mpr order)).2
    exact ⟨p,s,st,atCall,ne,order,fun d hd =>
      fault_windows_from_roster files s d st.2.2.1 ((methodFault d).mp hd)⟩
  · rintro ⟨p,s,st,atCall,ne,order,_⟩
    apply (diagnostic_iff _ _ _).mpr
    exact ⟨(check650_diagnostic_iff _ _ _).mpr
      ⟨ne,(original_order_exact _ _ _).mpr ⟨p,s,st,order⟩⟩,⟨p,st.1,atCall⟩⟩

def ReportWritten (files : List OriginalFile) (q : OriginalOccurrence) : Pilot650 → Prop
  | .resolved a => ResultWritten650 files q (.resolved a)
  | .staticRejected ds => DiagnosticWritten files q ds

def InputWritten (files : List OriginalFile) (q : OriginalOccurrence) : Prop :=
  ∃ p s, StaticWritten files q p s ∧
    ((CleanSourceWritten p ∧ OrderedFaultsWritten s []) ∨
      (AtWritten files p.call ∧ ∃ d ds, OrderedFaultsWritten s (d :: ds)))

/-- Every submitted packet admitted by the new gate is independently
explained using the same original path and occurrence. -/
theorem accepted_has_written_report (files : List OriginalFile) (q : OriginalOccurrence)
    (out : Pilot650) (h : checkPilot661 files q out = true) : ReportWritten files q out := by
  cases out with
  | resolved a =>
    exact check650_reverse files q (.resolved a) ((resolved_iff _ _ _).mp h)
  | staticRejected ds => exact (diagnostic_written_iff _ _ _).mp h

/-- This two-way result is for the candidate source relation. It does not
identify that relation with all yu-syntax grammar, nor assert a freeze. -/
theorem input_produces_checked_report (files : List OriginalFile) (q : OriginalOccurrence) :
    InputWritten files q ↔ ∃ out, ReportWritten files q out ∧ checkPilot661 files q out = true := by
  constructor
  · rintro ⟨p,s,st,⟨clean,noneFound⟩ | ⟨atCall,d,ds,order⟩⟩
    · have scan := (original_order_exact files q []).mpr ⟨p,s,st,noneFound⟩
      obtain ⟨out,written,checked⟩ :=
        ((scoped_loaded_method_static_holds650 files q).1 p s st).mp (Or.inl clean)
      cases out with
      | resolved a => exact ⟨.resolved a,written,(resolved_iff _ _ _).mpr checked⟩
      | staticRejected ds =>
        obtain ⟨ne,found⟩ := (check650_diagnostic_iff _ _ _).mp checked
        exact False.elim (ne (Option.some.inj (found.symm.trans scan)))
    · have scan := (original_order_exact files q (d::ds)).mpr ⟨p,s,st,order⟩
      have prior := (check650_diagnostic_iff _ _ _).mpr ⟨List.cons_ne_nil _ _,scan⟩
      have checked := (diagnostic_iff _ _ _).mpr ⟨prior,⟨p,st.1,atCall⟩⟩
      exact ⟨.staticRejected (d::ds),(diagnostic_written_iff _ _ _).mp checked,checked⟩
  · rintro ⟨out,written,checked⟩
    cases out with
    | resolved a =>
      obtain ⟨p,s,src,_,_,st,_,sc,srcWritten,_,_⟩ := written
      obtain ⟨scan,_⟩ := (check650_resolved_iff _ _ _).mp ((resolved_iff _ _ _).mp checked)
      obtain ⟨p',s',st',noneFound⟩ := (original_order_exact _ _ _).mp scan
      obtain ⟨rfl,rfl⟩ := static_same st st'
      exact ⟨p,s,st,Or.inl ⟨⟨sc,src,srcWritten⟩,noneFound⟩⟩
    | staticRejected ds =>
      obtain ⟨p,s,st,atCall,ne,order,_⟩ := written
      cases ds with
      | nil => contradiction
      | cons d rest => exact ⟨p,s,st,Or.inr ⟨atCall,d,rest,order⟩⟩

#print axioms diagnostic_written_iff
#print axioms accepted_has_written_report
#print axioms input_produces_checked_report

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I137661
