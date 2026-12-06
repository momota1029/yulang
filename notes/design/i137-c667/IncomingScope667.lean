import CandidateAgreement667
import Yulang.I137C663Prefix

namespace Dots.I137.C667.Mask
open Dots.I137.C666 I137Prefix661 I137Prefix663

/-- The earlier conservative lexer recognizes a clean root only in its
declared envelope. Failure is not a claim that real Rust rejects. -/
def incoming (raw : List UInt8) : Bool :=
  match TerminalWindow.parts raw with
  | none => false
  | some (prefixBytes,_) =>
    match String.fromUTF8? prefixBytes.toByteArray with
    | none => false
    | some prefixText =>
      (prefixText.toUTF8.data.toList == prefixBytes) &&
      (prefixBytes.isEmpty || incomingRootScoped prefixText.toList)

def IncomingWritten (raw : List UInt8) : Prop :=
  ∃ pre body prefixText,
    TerminalWindow.Shape raw pre body ∧ String.fromUTF8? pre.toByteArray = some prefixText ∧
    prefixText.toUTF8.data.toList = pre ∧
    (pre = [] ∨ (prefixText.toList.getLast? = some '\n' ∧ ReadsScoped initial prefixText.toList initial))

theorem incoming_written_exact (raw : List UInt8) :
    incoming raw = true ↔ IncomingWritten raw := by
  constructor
  · intro h
    unfold incoming at h
    split at h
    · contradiction
    · rename_i pre body p
      split at h
      · contradiction
      · rename_i s e
        simp only [Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,List.isEmpty_iff,incoming_scoped_exact] at h
        exact ⟨pre,body,s,(TerminalWindow.split_written_fixture _ _ _).mp p,e,h.1,h.2⟩
  · rintro ⟨pre,body,s,sh,decoded,byteEq,scope⟩
    have p := (TerminalWindow.split_written_fixture _ _ _).mpr sh
    have native : s.toByteArray.data.toList = pre := byteEq
    simp [incoming,p,decoded,native,incoming_scoped_exact,scope]

def scopedAgreement (path : String) (raw : List UInt8) (w : Range) (opener mark : Nat)
    (zones : List Range) (snapshot : OriginalWindowGuard.Observation) : Option Three :=
  if incoming raw then checkAgreement path raw w opener mark zones snapshot else none

theorem scoped_agreement_exact (path : String) (raw : List UInt8) (w : Range) (opener mark : Nat)
    (zones : List Range) (snapshot : OriginalWindowGuard.Observation) (t : Three) :
    scopedAgreement path raw w opener mark zones snapshot = some t ↔
      IncomingWritten raw ∧ Agreement path raw w opener mark zones snapshot t := by
  by_cases e : incoming raw = true
  · rw [scopedAgreement,ite_eq_left e,check_agreement_exact]
    simp [(incoming_written_exact _).mp e]
  · simp [scopedAgreement,e,← incoming_written_exact]

theorem scoped_refuses_if_previous_region_not_root (path : String) (raw pre body : List UInt8)
    (prefixText : String) (w : Range) (opener mark : Nat) (zones : List Range)
    (snap : OriginalWindowGuard.Observation)
    (shape : TerminalWindow.Shape raw pre body)
    (decoded : String.fromUTF8? pre.toByteArray = some prefixText)
    (notEmpty : pre ≠ []) (inactive : incomingRootScoped prefixText.toList = false) :
    scopedAgreement path raw w opener mark zones snap = none := by
  have p := (TerminalWindow.split_written_fixture _ _ _).mpr shape
  simp [scopedAgreement,incoming,p,decoded,notEmpty,inactive]

#print axioms incoming_written_exact
#print axioms scoped_agreement_exact
#print axioms scoped_refuses_if_previous_region_not_root

end Dots.I137.C667.Mask
