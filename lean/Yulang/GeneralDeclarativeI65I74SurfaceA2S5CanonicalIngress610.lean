import Yulang.GeneralDeclarativeI65I74SurfaceA2S5CanonicalBoundary610

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Canonical610
open SurfaceA2Goal594 S1 S1.File596 S1.Frame597 S4 S5 Childless Packet609 PostOutput

private theorem a_preparation_recovers_its_file_from_original_bytes
    {b : ByteArray} {q : Nat} {p : Prepared} (h : prepareOriginal b q = some p) :
    AuthoredFile b p.origins.file := by
  cases lex : recoverLexicalTransfer b with
  | none => simp [prepareOriginal,lex] at h
  | some orig =>
    cases decls : S3.lowerOriginal b with
    | none => simp [prepareOriginal,lex,decls] at h
    | some d =>
      cases rules : S4.lowerOriginal b q with
      | none => simp [prepareOriginal,lex,decls,rules] at h
      | some s =>
        cases solved : solveAssignment s bottomParams with
        | none => simp [prepareOriginal,lex,decls,rules,solved] at h
        | some m =>
          have same : (⟨orig,d,s,m⟩ : Prepared) = p := by
            simpa [prepareOriginal,lex,decls,rules,solved] using h
          subst p
          exact (recoverLexicalTransfer_iff_original_reference.mp lex).1

private theorem a_roster_result_came_from_the_same_preparation
    {b : ByteArray} {q : Nat} {p : Prepared} {ss : List Seat}
    (h : rosterOriginal b q = some (p,ss)) : prepareOriginal b q = some p := by
  unfold rosterOriginal at h
  cases prep : prepareOriginal b q with
  | none => simp [prep] at h
  | some x =>
    cases written : atStmt x.origins.file q with
    | none => simp [prep,written] at h
    | some stmt =>
      cases stmt <;> simp [prep,written] at h
      exact congrArg some h.1

theorem lower_original_packet_recovers_an_authored_file_and_call_without_input_assumptions
    {b : ByteArray} {q : Nat} {p : Packet} (run : lowerOriginalPacket b q = some p) :
    AuthoredFile b p.original ∧ p.occurrence = q ∧ ∃ c, CallAt p.original q c := by
  cases roster : rosterOriginal b q with
  | none => simp [lowerOriginalPacket,roster] at run
  | some pair =>
    obtain ⟨prepared,seats⟩ := pair
    cases seats with
    | nil => simp [lowerOriginalPacket,roster] at run
    | cons seat tail =>
      cases tail with
      | cons other rest => simp [lowerOriginalPacket,roster] at run
      | nil =>
        cases onCall : atStmt prepared.origins.file q with
        | none => simp [lowerOriginalPacket,roster,onCall] at run
        | some stmt =>
          cases stmt <;> simp [lowerOriginalPacket,roster,onCall] at run
          rename_i c
          cases eligible : I116.eligibleRoles prepared.origins.file c with
          | nil => simp [eligible] at run
          | cons row tail =>
            cases tail with
            | cons other more => simp [eligible] at run
            | nil =>
              obtain ⟨i,r⟩ := row
              by_cases same : seat.roleOwner = i
              · simp [eligible,same] at run
                subst p
                exact ⟨a_preparation_recovers_its_file_from_original_bytes
                  (a_roster_result_came_from_the_same_preparation roster),rfl,c,onCall⟩
              · simp [eligible,same] at run

/-- The boundary does not assume a well-formed File or a good call as
an input premise: both are recovered from the bytes of every accept. -/
theorem untrusted_original_bytes_iff_recovered_authored_call_and_exact_physical_evidence
    {b : ByteArray} {q : Nat} {r : Report} {w : I116.FileWire} :
    checkOriginalBytes b q r w = true ↔
      ∃ f c p, AuthoredFile b f ∧ CallAt f q c ∧ lowerOriginalPacket b q = some p ∧
        ExactPhysicalFileEvidence b f q c p r w := by
  constructor
  · intro yes
    cases lower : lowerOriginalPacket b q with
    | none => simp [checkOriginalBytes,lower] at yes
    | some p =>
      obtain ⟨auth,_,c,call⟩ := lower_original_packet_recovers_an_authored_file_and_call_without_input_assumptions lower
      obtain ⟨p',sameLower,exact⟩ := (check_original_bytes_iff_exact_fitted_physical_evidence auth call).mp yes
      exact ⟨p.original,c,p',auth,call,by simpa only [lower] using sameLower,exact⟩
  · rintro ⟨f,c,p,auth,call,lower,exact⟩
    exact (check_original_bytes_iff_exact_fitted_physical_evidence auth call).mpr ⟨p,lower,exact⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Canonical610
