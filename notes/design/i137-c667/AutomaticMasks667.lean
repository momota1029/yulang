import SelectedLiteral667

namespace Dots.I137.C667.Mask
open Dots.I137.C666 Dots.I137.C667.Quotes

def noQuotes (s : List UInt8) : Bool := s.all (fun b => !byteQuote b)

theorem no_quotes_exact (s : List UInt8) : noQuotes s = true ↔ (34 : UInt8) ∉ s := by
  simp only [noQuotes,List.all_eq_true,Bool.not_eq_true',byteQuote,beq_eq_false_iff_ne]
  constructor
  · intro h fromMember
    exact h 34 fromMember rfl
  · intro no b belongs eq
    exact no (eq ▸ belongs)

/-- Automatic masking is a deliberately small envelope: a terminal line
with no ASCII quote, or exactly its first certified complete plain literal
and no further quote. This does not claim the line contains no other
opaque syntax; candidate geometry still needs same-parse observations. -/
def automaticMasks (raw : List UInt8) : Option (List Range) :=
  if incoming raw then do
    let (_,line) ← TerminalWindow.parts raw
    if noQuotes line then some []
    else do
      let r ← firstPlainMask raw
      if noQuotes (raw.drop r.hi) then some [r] else none
  else none

def AutoWritten (raw : List UInt8) (zones : List Range) : Prop :=
  (IncomingWritten raw ∧ ∃ pre line,
    TerminalWindow.Shape raw pre line ∧ (34 : UInt8) ∉ line ∧ zones = []) ∨
  (IncomingWritten raw ∧ ∃ pre line r,
    TerminalWindow.Shape raw pre line ∧ (34 : UInt8) ∈ line ∧
    SourceMaskWritten raw r ∧ (34 : UInt8) ∉ raw.drop r.hi ∧ zones = [r])

theorem automatic_masks_exact (raw : List UInt8) (zones : List Range) :
    automaticMasks raw = some zones ↔ AutoWritten raw zones := by
  constructor
  · intro h
    unfold automaticMasks at h
    split at h
    · rename_i e
      have root := (incoming_written_exact _).mp e
      cases p : TerminalWindow.parts raw with
      | none => simp [p] at h
      | some pair =>
        obtain ⟨pre,line⟩ := pair
        have sh := (TerminalWindow.split_written_fixture _ _ _).mp p
        rw [p] at h
        dsimp at h
        split at h
        · rename_i no
          exact Or.inl ⟨root,pre,line,sh,(no_quotes_exact _).mp no,(Option.some.inj h).symm⟩
        · rename_i no
          have yes : (34 : UInt8) ∈ line := by
            by_cases m : (34 : UInt8) ∈ line
            · exact m
            · exact False.elim (no ((no_quotes_exact _).mpr m))
          cases k : firstPlainMask raw with
          | none => simp [k] at h
          | some r =>
            rw [k] at h
            dsimp at h
            split at h
            · rename_i rest
              exact Or.inr ⟨root,pre,line,r,sh,yes,(first_mask_exact _ _).mp k,
                (no_quotes_exact _).mp rest,(Option.some.inj h).symm⟩
            · contradiction
    · contradiction
  · intro h
    rcases h with ⟨ok,pre,line,shape,no,rfl⟩ | ⟨ok,pre,line,r,shape,has,auth,empty,rfl⟩
    · have i := (incoming_written_exact _).mpr ok
      have p := (TerminalWindow.split_written_fixture _ _ _).mpr shape
      have no' := (no_quotes_exact _).mpr no
      simp [automaticMasks,i,p,no']
    · have i := (incoming_written_exact _).mpr ok
      have p := (TerminalWindow.split_written_fixture _ _ _).mpr shape
      have r' := (first_mask_exact _ _).mpr auth
      have no := (no_quotes_exact _).mpr empty
      have yes : noQuotes line = false :=
        Bool.eq_false_iff.mpr (fun q => (no_quotes_exact _).mp q has)
      simp [automaticMasks,i,p,yes,r',no]

theorem automatic_masks_have_at_most_one (raw : List UInt8) (zones : List Range)
    (h : automaticMasks raw = some zones) : zones.length ≤ 1 := by
  rcases (automatic_masks_exact _ _).mp h with ⟨_,_,_,_,_,rfl⟩|⟨_,_,_,_,_,_,_,_,rfl⟩ <;> simp

theorem automatic_never_claims_multiple_unhandled_quotes (raw : List UInt8) (r : Range)
    (h : automaticMasks raw = some [r]) : (34 : UInt8) ∉ raw.drop r.hi := by
  rcases (automatic_masks_exact _ _).mp h with ⟨_,_,_,_,_,bad⟩|⟨_,_,_,z,_,_,_,safe,same⟩
  · contradiction
  · simp only [List.cons.injEq] at same
    rw [same.1]
    exact safe

#print axioms no_quotes_exact
#print axioms automatic_masks_exact
#print axioms automatic_masks_have_at_most_one
#print axioms automatic_never_claims_multiple_unhandled_quotes

end Dots.I137.C667.Mask
