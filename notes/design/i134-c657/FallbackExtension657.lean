import FallbackMember657

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

namespace C657Fallback

/-- Separate sum, not a synthesized legacy result. The new payload
contains a bounded classification and an optional original literal body,
not a compiler dictionary, producer, released token or value wire. -/
inductive ExtendedFallback657 where
  | previous (v : FinalView655)
  | literalFallback (r : OriginalElection) (sourceMember : Option LiteralMember654)
  deriving DecidableEq, Repr

def runExtendedFallback657 (files : List OriginalFile) (q : OriginalOccurrence) :
    Option ExtendedFallback657 :=
  match runFinalView655 files q with
  | some v => some (.previous v)
  | none =>
    (runClosedLiteralFallback657 files q).map fun r =>
      .literalFallback r (readClosedFallbackMember657 files q)

def OptionalFallbackMemberWritten657 (files : List OriginalFile) (q : OriginalOccurrence) :
    Option LiteralMember654 → Prop
  | none => ∀ member, ¬ ClosedFallbackMemberWritten657 files q member
  | some member => ClosedFallbackMemberWritten657 files q member

theorem optional_fallback_member_exact657 (files : List OriginalFile) (q : OriginalOccurrence)
    (member : Option LiteralMember654) :
    readClosedFallbackMember657 files q = member ↔ OptionalFallbackMemberWritten657 files q member := by
  cases member with
  | some x => exact closed_fallback_member_exact657 files q x
  | none =>
    constructor
    · intro read x written
      have witnessed := (closed_fallback_member_exact657 _ _ _).mpr written
      rw [read] at witnessed
      contradiction
    · intro absent
      cases found : readClosedFallbackMember657 files q with
      | none => rfl
      | some x => exact False.elim (absent x ((closed_fallback_member_exact657 _ _ _).mp found))

def ExtendedFallbackWritten657 (files : List OriginalFile) (q : OriginalOccurrence) :
    ExtendedFallback657 → Prop
  | .previous v => FinalViewWritten655 files q v
  | .literalFallback r member =>
    (∀ v, ¬ FinalViewWritten655 files q v) ∧
    ClosedLiteralFallbackWritten657 files q r ∧ OptionalFallbackMemberWritten657 files q member

theorem extended_fallback_exact657 (files : List OriginalFile) (q : OriginalOccurrence)
    (out : ExtendedFallback657) :
    runExtendedFallback657 files q = some out ↔ ExtendedFallbackWritten657 files q out := by
  constructor
  · intro h
    cases old : runFinalView655 files q with
    | some v =>
      have eq : ExtendedFallback657.previous v = out := by
        simpa [runExtendedFallback657,old] using h
      subst out
      exact (final_view_exact655 _ _ _).mp old
    | none =>
      have h' : (runClosedLiteralFallback657 files q).map
          (fun r => .literalFallback r (readClosedFallbackMember657 files q)) = some out := by
        simpa [runExtendedFallback657,old] using h
      obtain ⟨r,hr,rfl⟩ := Option.map_eq_some_iff.mp h'
      refine ⟨?_,(closed_literal_fallback_exact657 _ _ _).mp hr,
        (optional_fallback_member_exact657 _ _ _).mp rfl⟩
      intro v source
      have mismatch := (final_view_exact655 _ _ _).mpr source
      rw [old] at mismatch
      contradiction
  · cases out with
    | previous v =>
      intro p
      simp [runExtendedFallback657,(final_view_exact655 _ _ _).mpr p]
    | literalFallback r m =>
      rintro ⟨noOld,source,member⟩
      have oldNone : runFinalView655 files q = none := by
        cases run : runFinalView655 files q with
        | none => rfl
        | some v => exact False.elim (noOld v ((final_view_exact655 _ _ _).mp run))
      simp [runExtendedFallback657,oldNone,(closed_literal_fallback_exact657 _ _ _).mpr source,
        (optional_fallback_member_exact657 _ _ _).mpr member]

/-- Arbitrary accepted legacy outputs, including static diagnostics,
are preserved verbatim and do not consult the new fallback. -/
theorem extended_preserves_every_old657 {files : List OriginalFile} {q : OriginalOccurrence}
    {v : FinalView655} (old : runFinalView655 files q = some v) :
    runExtendedFallback657 files q = some (.previous v) := by
  simp [runExtendedFallback657,old]

#print axioms optional_fallback_member_exact657
#print axioms extended_fallback_exact657
#print axioms extended_preserves_every_old657
end C657Fallback
