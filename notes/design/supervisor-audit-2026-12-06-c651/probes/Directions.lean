import Audit.I136C651Literal
import Yulang.GeneralDeclarativeI65I74SurfaceA2I136Inert651

/-! Independent applications of the frozen C651 theorem. The runtime probe checks
each byte of the embedded supervisor bundle against the original fixtures. -/

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I136

private def exactPacket : Pilot650 :=
  .staticRejected [⟨.unexpected, ⟨"AuditOne", ⟨"entry.yu", 14, 751, 759⟩⟩,
    ⟨"AuditOne", ⟨"spare.yu", 1, 67, 75⟩⟩, ⟨"audit", ⟨"entry.yu", 14, 774, 779⟩⟩,
    ⟨"wrong", ⟨"spare.yu", 1, 131, 136⟩⟩⟩]

/-- On the complete supervisor bundle, the fixed theorem derives the written
domain from the exact checked packet and returns a checked written result. -/
theorem independent_original_application :
    (ResultWritten651 auditFiles651 auditSite651 exactPacket ∧
      checkPilot651 auditFiles651 auditSite651 exactPacket = true) ∧
    (∃ out, ResultWritten651 auditFiles651 auditSite651 out ∧
      checkPilot651 auditFiles651 auditSite651 out = true) := by
  have checked : checkPilot651 auditFiles651 auditSite651 exactPacket = true :=
    audit_exact_application651.2.2
  have fixed := scoped_diagnostic_occurrence_holds651 auditFiles651 auditSite651
  have written := fixed.2 exactPacket checked
  have fault : MethodFaultWritten auditRoster651 auditFault651 :=
    ((faults_sound_complete auditRoster651 [auditFault651] audit_fault_exact651).2
      auditFault651).mp List.mem_cons_self
  have existsChecked := (input_only_iff651 auditFiles651 auditSite651).mp
    ⟨auditPack651, auditRoster651, audit_original_static_written651,
      Or.inr ⟨audit_occurrence_written651, auditFault651, fault⟩⟩
  exact ⟨⟨written, checked⟩, existsChecked⟩

/-- With a loaded fault and no written occurrence at the derived site, both
sides of the frozen iff are false, even when the static premise holds. -/
theorem independent_false_with_fault
    (files : List OriginalFile) (q : OriginalOccurrence) (p : PackedEntry)
    (s : LoadedMethods) (d : MethodFault) (hs : StaticWritten files q p s)
    (fault : MethodFaultWritten s d) (noCall : ¬ OccurrenceWritten files p.call) :
    ¬ ((CleanSourceWritten651 p ∧ ∀ f, ¬ MethodFaultWritten s f) ∨
      (OccurrenceWritten files p.call ∧ ∃ f, MethodFaultWritten s f)) ∧
    ¬ ∃ out, ResultWritten651 files q out ∧ checkPilot651 files q out = true := by
  have noDomain : ¬ ((CleanSourceWritten651 p ∧ ∀ f, ¬ MethodFaultWritten s f) ∨
      (OccurrenceWritten files p.call ∧ ∃ f, MethodFaultWritten s f)) := by
    rintro (⟨_, noFault⟩ | ⟨call, _⟩)
    · exact noFault d fault
    · exact noCall call
  exact ⟨noDomain, fun result => noDomain
    (((scoped_diagnostic_occurrence_holds651 files q).1 p s hs).mpr result)⟩

/-- A concretely spelled boolean binding fails the independent written-call
condition even when it is the original window's text. -/
theorem independent_plain_line_false : ¬ ConsumerLineWritten "my answer = true" := by
  intro written
  have check := (consumer_line_exact "my answer = true").mpr written
  contradiction

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125Upper643

/-- The occurrence reader accepts the malformed conditional as an ordinary
two-name argument. The runtime probe checks this in the original file. -/
theorem independent_reserved_argument_written :
    ConsumerLineWritten "my answer = ({slot: wind released}).render (if else)" := by
  -- Expose the ordinary argument branch without reducing the whole reader.
  have notList : "if else".startsWith "[" = false := by decide +kernel
  have notRecord : "if else".startsWith "{" = false := by decide +kernel
  have noColon : "if else".contains ':' = false := by
    rw [String.contains_char_eq]
    decide +kernel
  have names : parseCallNames "if else" = some ("if", "else") := by decide +kernel
  have parsedArg : parseArg "if else" = some (.direct "if" "else") := by
    simp only [parseArg, notList, notRecord, noColon, Bool.false_eq_true,
      ite_false, names, Option.bind_eq_bind, Option.bind_some]
  -- Check the delimiters and reuse the same receiver shape as the original call.
  have framed : unframe "my answer = ({slot: wind released}).render (if else)" "my " ")" =
      some "answer = ({slot: wind released}).render (if else" := by decide +kernel
  have binding : splitFirst "answer = ({slot: wind released}).render (if else" " = (" =
      some ("answer", "{slot: wind released}).render (if else") := by decide +kernel
  have receiver : splitFirst "{slot: wind released}).render (if else" ")." =
      some ("{slot: wind released}", "render (if else") := by decide +kernel
  have method : splitFirst "render (if else" " (" =
      some ("render", "if else") := by decide +kernel
  have bindingName : ident "answer" = some "answer" := by decide +kernel
  have methodName : ident "render" = some "render" := by decide +kernel
  refine ⟨"answer", "{slot: wind released}", "render", .direct "if" "else", ?_,
    by decide +kernel, ?_⟩
  · simp only [readCallLine, Option.bind_eq_bind, framed, binding, receiver, method,
      bindingName, methodName, parsedArg, Option.bind_some]
    rfl
  · have notList : "{slot: wind released}".startsWith "[" = false := by decide +kernel
    have isRecord : "{slot: wind released}".startsWith "{" = true := by decide +kernel
    have fields : unframe "{slot: wind released}" "{" "}" =
        some "slot: wind released" := by decide +kernel
    have field : split2 "slot: wind released" ": " =
        some ("slot", "wind released") := by decide +kernel
    have recordNames : parseCallNames "wind released" = some ("wind", "released") :=
      by decide +kernel
    have fieldName : ident "slot" = some "slot" := by decide +kernel
    refine Or.inl ⟨.record "slot" "wind" "released", ?_, by decide +kernel⟩
    simp only [parseArg, notList, isRecord, fields, field, recordNames, fieldName,
      Bool.false_eq_true, ite_false, ite_true, Option.bind_eq_bind, Option.bind_some]

/-- Packet membership in the written relation permits an extra occurrence of
a fault. The separate checker equality fixes the exact list. -/
theorem independent_written_packet_allows_duplicate :
    ResultWritten651 auditFiles651 auditSite651 (.staticRejected [auditFault651, auditFault651]) := by
  obtain ⟨p, s, hs, call, _, mem, windows⟩ := audit_exact_application651.2.1
  refine ⟨p, s, hs, call, by simp, ?_, ?_⟩
  · intro d
    simpa [List.mem_cons, List.mem_nil_iff, or_self] using mem d
  · intro d hd
    apply windows d
    simpa [List.mem_cons, List.mem_nil_iff, or_self] using hd

#check input_only_iff651
#check check651_resolved_iff
#check replace_unloaded_occurrence_equal651
#print axioms independent_original_application
#print axioms independent_false_with_fault
#print axioms independent_plain_line_false
#print axioms independent_reserved_argument_written
#print axioms independent_written_packet_allows_duplicate
#print axioms replace_unloaded_occurrence_equal651

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I136
