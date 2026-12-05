import FallbackRoster657

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125Upper643
open I133

namespace C657Fallback
open C657Opaque

/-- Byte-qualified front, clean statics, actual argument, ordered
closed rows, then non-inspecting election. The output is only the
election; it is not the whole language judgment or a dictionary. -/
def ClosedLiteralFallbackWritten657 (files : List OriginalFile) (q : OriginalOccurrence)
    (r : OriginalElection) : Prop :=
  ∃ front st fld row hs xs,
    FrontierWritten655 files q front ∧ UpperStaticWritten655 files front.entry q st ∧
    st.terminal.receiver = .field fld ∧ st.faults = [] ∧
    fld.field ≠ st.terminal.parts.method ∧ BoundRowWritten655 front.entry st.terminal row ∧
    Corresponds (ClosedFallbackHeadWritten front.entry) (binaryStaticImpls st.methods) hs ∧
    OpaqueRoster fld.field (hs.filter
      (fallbackHeadVisible front.entry st.terminal.parts.method row.nominal)) xs ∧
    classifyOpaque xs = r

theorem closed_literal_fallback_exact657 (files : List OriginalFile) (q : OriginalOccurrence)
    (r : OriginalElection) :
    runClosedLiteralFallback657 files q = some r ↔
      ClosedLiteralFallbackWritten657 files q r := by
  constructor
  · intro h
    unfold runClosedLiteralFallback657 at h
    obtain ⟨f,rf,rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨st,rs,body⟩ := Option.bind_eq_some_iff.mp rest
    cases recv : st.terminal.receiver with
    | nominal n => simp [recv] at body
    | field fld =>
      simp only [recv] at body
      split at body
      · rename_i allowed
        obtain ⟨row,rr,tail⟩ := Option.bind_eq_some_iff.mp body
        obtain ⟨hs,rh,run⟩ := Option.bind_eq_some_iff.mp tail
        obtain ⟨xs,abs,dec⟩ := (opaque_election_exact657 _ _ _).mp run
        exact ⟨f,st,fld,row,hs,xs,(frontier_exact655 _ _ _).mp rf,
          (upper_static_exact655 _ _ _ _).mp rs,recv,allowed.1,allowed.2,
          (bound_row_exact655 _ _ _).mp rr,(closed_fallback_roster_exact657 _ _ _).mp rh,abs,dec⟩
      · contradiction
  · rintro ⟨f,st,fld,row,hs,xs,front,stat,recv,clear,missing,arg,roster,abs,dec⟩
    have fr := (frontier_exact655 _ _ _).mpr front
    have sr := (upper_static_exact655 _ _ _ _).mpr stat
    have rr := (bound_row_exact655 _ _ _).mpr arg
    have hr := (closed_fallback_roster_exact657 _ _ _).mpr roster
    have verdict := (opaque_election_exact657 _ _ _).mpr ⟨xs,abs,dec⟩
    simp [runClosedLiteralFallback657,fr,sr,recv,clear,missing,rr,hr,verdict]

#print axioms closed_literal_fallback_exact657
end C657Fallback
