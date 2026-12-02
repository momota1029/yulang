import Yulang.GeneralDeclarativeI65I74SurfaceExactFileAcceptance589
import Yulang.GeneralDeclarativeI65I74SurfaceReceiverRow589

/-! Audit the outer File boundary without assuming an actual call as
a theorem premise. This doesn't authenticate an arbitrary Packet. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3
namespace Acceptance589

open Runner588
open InputCoordinates475 (rawAt)
open Flat481 (FlatReport FlatWitness check_full_flat)

theorem emitted_tape_lookup_is_exact_even_outside_the_statement_list
    {f : File} (sc : SyntaxScope f) (q i : Nat) :
    (Emit574.emittedTape f q).atStatement i = f.statements[i]? := by
  have sp := (Emit574.syntax_scope_has_text_and_spans sc).1
  cases atF : f.statements[i]? with
  | some s => exact Emit574.emitted_tape_reads_original_statement sp atF
  | none =>
    have noTop : (Emit574.topCatalog f)[i]? = none := by
      rw [List.getElem?_eq_none_iff] at atF ⊢
      rwa [Emit574.top_catalog_length]
    simp [Tape.atStatement,Emit574.emittedTape,noTop]

theorem file_lower_success_proves_scope_and_actual_call
    {f : File} {q : Nat} {p : Packet}
    (lp : surfaceRunner588.lower f q = some p) :
    SyntaxScope f ∧ ∃ c, CallAt f q c := by
  change lowerAuthoredFile588 f q = some p at lp
  have sc : SyntaxScope f := by
    apply Classical.byContradiction
    intro bad
    simp [lowerAuthoredFile588,bad] at lp
  refine ⟨sc,?_⟩
  let t := Emit574.emittedTape f q
  have te : Emit574.emit f q = some t := rfl
  cases typed : Lower576.lower t with
  | none => simp [lowerAuthoredFile588,sc,te,typed] at lp
  | some value =>
    have tt : t.atStatement t.callOwner = f.statements[q]? :=
      emitted_tape_lookup_is_exact_even_outside_the_statement_list sc q q
    cases e : f.statements[q]? with
    | none => simp [Lower576.lower,tt,e] at typed
    | some x =>
      cases st : x.value <;> simp [Lower576.lower,tt,e,st] at typed
      next raw => exact ⟨raw,by simp [CallAt,atStmt,e,st]⟩

/-- No caller assumption: ordinary File acceptance is equivalent to
actual scoped input, its exact lower, and the independent readback
with only the two additional constraints not forced by that input. -/
theorem file_gate_exact_without_caller_premises
    (f : File) (q : Nat) (r : SelectedReport) (w : SurfaceWire) :
    checkOriginalFile588 f q (.source r) (.source w) = true ↔
    SyntaxScope f ∧ ∃ c p s, CallAt f q c ∧ surfaceRunner588.lower f q = some p ∧
      SamePacket f q c p ∧ ReadsProblem p.problem q r w ∧
      ExactSelectedReport f c s r.dictionary r ∧ ReadsMarks f c s w ∧
      w.rawAddresses = List.range (rawAt p.problem).equations.length ∧ w.steps = [] := by
  constructor
  · intro ok
    have lowering : ∃ p, surfaceRunner588.lower f q = some p := by
      cases lp : surfaceRunner588.lower f q with
      | none => simp [checkOriginalFile588,lp] at ok
      | some p => exact ⟨p,rfl⟩
    obtain ⟨p,lp⟩ := lowering
    obtain ⟨sc,c,ca⟩ := file_lower_success_proves_scope_and_actual_call lp
    obtain ⟨p',lp',same,prob,⟨_,addr,steps⟩,s,rep,marks⟩ :=
      accepted_file_has_exact_independent_reference sc ca ok
    exact ⟨sc,c,p',s,ca,lp',same,prob,rep,marks,addr,steps⟩
  · rintro ⟨sc,c,p,s,ca,lp,same,prob,rep,marks,addr,steps⟩
    exact exact_independent_reference_is_accepted_by_file sc ca lp
      ⟨same,prob,⟨reading_actual_receiver_forces_ordinal_zero sc ca lp prob,addr,steps⟩,s,rep,marks⟩

theorem legacy_file_gate_forwards_only_the_lowered_problem
    (f : File) (q : Nat) (r : FlatReport) (w : FlatWitness) :
    checkOriginalFile588 f q (.legacy r) (.legacy w) = true ↔
      ∃ p, surfaceRunner588.lower f q = some p ∧ check_full_flat p.problem r w = true := by
  cases lp : surfaceRunner588.lower f q <;> simp [checkOriginalFile588,lp,check]

theorem file_gate_mixed_tags_always_false
    (f : File) (q : Nat) (r : SelectedReport) (w : SurfaceWire) (r' : FlatReport) (w' : FlatWitness) :
    checkOriginalFile588 f q (.source r) (.legacy w') = false ∧
      checkOriginalFile588 f q (.legacy r') (.source w) = false := by
  cases lp : surfaceRunner588.lower f q <;> simp [checkOriginalFile588,lp,check]

end Acceptance589
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3
