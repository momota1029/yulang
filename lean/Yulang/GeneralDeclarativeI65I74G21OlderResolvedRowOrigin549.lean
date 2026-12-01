import Yulang.GeneralDeclarativeI65I74G21ResolvedClosedEffect549

/-! This reader is for a *prior* fixed elaboration frame, not for the
currently free row variables appearing in a captured visible comparison. -/
namespace Yulang.G21OriginalKind535.FixedEffect545
open Core.PresenceGeneration (RowTerm)

def OlderResolvedRowFrame (lookup : Nat → Option ResolvedEffectTree)
    (old : AuthoredAssignment541) : Prop :=
  ∀ n t, lookup n = some t → (old n).2 = t.row ∧ AllOccurrencesResolved t

inductive ReadableOlderRow (lookup : Nat → Option ResolvedEffectTree) : RowTerm Nat → Prop where
  | empty : ReadableOlderRow lookup .empty
  | var {n t} : lookup n = some t → ReadableOlderRow lookup (.var n)
  | join {a b} : ReadableOlderRow lookup a → ReadableOlderRow lookup b →
      ReadableOlderRow lookup (.join a b)

def readOlderResolvedRow (lookup : Nat → Option ResolvedEffectTree) : RowTerm Nat → Option ResolvedEffectTree
  | .empty => some .nil
  | .var n => lookup n
  | .join a b => do
    let left ← readOlderResolvedRow lookup a
    let right ← readOlderResolvedRow lookup b
    pure (.union left right)

theorem old_row_syntax_reads_exactly_when_its_own_previous_variables_are_available
    (lookup : Nat → Option ResolvedEffectTree) (r : RowTerm Nat) :
    (∃ t, readOlderResolvedRow lookup r = some t) ↔ ReadableOlderRow lookup r := by
  constructor
  · induction r with
    | empty => intro _; exact .empty
    | var _ => rintro ⟨t,h⟩; exact .var h
    | join a b ia ib =>
      rintro ⟨t,got⟩
      unfold readOlderResolvedRow at got
      obtain ⟨l,readL,rest⟩ := Option.bind_eq_some_iff.mp got
      obtain ⟨r,readR,_⟩ := Option.bind_eq_some_iff.mp rest
      exact .join (ia ⟨l,readL⟩) (ib ⟨r,readR⟩)
  · intro h
    induction h with
    | empty => exact ⟨.nil,rfl⟩
    | var eq => exact ⟨_,eq⟩
    | join _ _ ia ib =>
      obtain ⟨l,readL⟩ := ia
      obtain ⟨r,readR⟩ := ib
      exact ⟨.union l r,by simp [readOlderResolvedRow,readL,readR]⟩

theorem reading_old_row_variables_never_uses_current_free_rows
    (lookup : Nat → Option ResolvedEffectTree) {old : AuthoredAssignment541}
    (ok : OlderResolvedRowFrame lookup old) (r : RowTerm Nat) {t : ResolvedEffectTree}
    (read : readOlderResolvedRow lookup r = some t) :
    r.eval CommonNominalFullCarrier.model old = t.row ∧ AllOccurrencesResolved t := by
  induction r generalizing t with
  | empty =>
    cases Option.some.inj read
    refine ⟨?_,.nil⟩
    funext o
    exact propext ⟨False.elim,fun h => by cases h⟩
  | var n => exact ok n t read
  | join a b ia ib =>
    unfold readOlderResolvedRow at read
    obtain ⟨l,readL,rest⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨r,readR,done⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj done
    obtain ⟨left,cl⟩ := ia readL
    obtain ⟨right,cr⟩ := ib readR
    refine ⟨?_,.union cl cr⟩
    change Common.rowJoin (a.eval CommonNominalFullCarrier.model old)
        (b.eval CommonNominalFullCarrier.model old) = (ResolvedEffectTree.union l r).row
    rw [left,right]
    funext o
    apply propext
    constructor
    · rintro (hl|hr)
      · exact .left hl
      · exact .right hr
    · intro h
      cases h with
      | left h => exact .inl h
      | right h => exact .inr h

end Yulang.G21OriginalKind535.FixedEffect545
