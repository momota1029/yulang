import NominalGap657

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655
open I125Upper643

namespace C658Bare

/-- A canonical one-line declaration *without* a companion block.
The lexical boundary deliberately excludes general struct bodies. -/
def bareOwner (n : NomLit) : String :=
  "struct " ++ n.owner ++ " { " ++ n.label ++ ": " ++ n.inputEnum ++ " }"

structure BareNominal where
  owner : Block
  enumeration : Block
  deriving DecidableEq, Repr

def BareNominalWritten (e : ReadEntry) (n : NomLit) (req : String) (b : BareNominal) : Prop :=
  writtenOwnerBlocks655 e n.owner = [b.owner] ∧ b.owner.text = bareOwner n ∧
    '\n' ∉ b.owner.text.toList ∧ n.label ≠ req ∧
    writtenEnumBlocks655 e n.inputEnum = [b.enumeration] ∧
    b.enumeration.text = nominalEnumText655 n

def readBareNominal (e : ReadEntry) (n : NomLit) (req : String) : Option BareNominal := do
  let owner ← unique (writtenOwnerBlocks655 e n.owner)
  let enumBlock ← unique (writtenEnumBlocks655 e n.inputEnum)
  if owner.text = bareOwner n ∧ '\n' ∉ owner.text.toList ∧ n.label ≠ req ∧
      enumBlock.text = nominalEnumText655 n then
    some ⟨owner,enumBlock⟩
  else none

theorem bare_nominal_exact658 (e : ReadEntry) (n : NomLit) (req : String) (b : BareNominal) :
    readBareNominal e n req = some b ↔ BareNominalWritten e n req b := by
  constructor
  · intro h
    unfold readBareNominal at h
    obtain ⟨owner,ow,eq⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨enumBlock,en,last⟩ := Option.bind_eq_some_iff.mp eq
    split at last
    · rename_i g
      cases Option.some.inj last
      exact ⟨(unique_exact _ _).mp ow,g.1,g.2.1,g.2.2.1,(unique_exact _ _).mp en,g.2.2.2⟩
    · contradiction
  · rintro ⟨ow,ot,clean,missing,en,et⟩
    cases b
    dsimp only at ow ot clean en et
    rw [ot] at clean
    simp [readBareNominal,(unique_exact _ _).mpr ow,(unique_exact _ _).mpr en,ot,clean,missing,et]

theorem bare_nominal_has_no_existing_upper_choice658 {e : ReadEntry} {t : UpperTerminal655}
    {n : NomLit} {b : BareNominal} (recv : t.receiver = .nominal n)
    (h : BareNominalWritten e n t.parts.method b) :
    ∀ v, ¬ UpperChoiceWritten655 e t v := by
  intro v hv
  simp only [UpperChoiceWritten655,recv] at hv
  obtain ⟨d,⟨ow,parsed,_,_,_⟩,_,_⟩ := hv
  have owner : d.owner = b.owner := by rw [h.1] at ow; exact (List.cons.inj ow).1.symm
  have one : splitAll d.owner.text "\n" = [d.owner.text] :=
    splitAll_clean_token623 '\n' [] _ _ rfl (owner.symm ▸ h.2.2.1)
  have r : readCompanion d.owner.text = none := by
    simp only [readCompanion,splitFirst,one,Option.bind_eq_bind,Option.bind_none]
  have parsedBody := parsed.1
  rw [r] at parsedBody
  contradiction

/-- A real opened marked occurrence in the existing static fragment,
where a structurally valid bare owner witnesses absence rather than
a failed or malformed decode being treated as absence. -/
def BareGapWritten (files : List OriginalFile) (q : OriginalOccurrence) (b : BareNominal) : Prop :=
  ∃ f st n, FrontierWritten655 files q f ∧ upperEnvelopeMarker f.parts.receiver = true ∧
    UpperStaticWritten655 files f.entry q st ∧ st.faults = [] ∧
    st.terminal.receiver = .nominal n ∧ BareNominalWritten f.entry n st.terminal.parts.method b

def readBareGap (files : List OriginalFile) (q : OriginalOccurrence) : Option BareNominal := do
  let f ← readFrontier655 files q
  let st ← readUpperStatic655 files f.entry q
  let .nominal n := st.terminal.receiver | none
  if upperEnvelopeMarker f.parts.receiver && decide (st.faults = []) then
    readBareNominal f.entry n st.terminal.parts.method
  else none

theorem bare_gap_exact658 (files : List OriginalFile) (q : OriginalOccurrence) (b : BareNominal) :
    readBareGap files q = some b ↔ BareGapWritten files q b := by
  constructor
  · intro h
    unfold readBareGap at h
    obtain ⟨f,fr,a⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨st,sr,last⟩ := Option.bind_eq_some_iff.mp a
    split at last
    · rename_i n recv
      split at last
      · rename_i p
        obtain ⟨mark,clean⟩ := Bool.and_eq_true_iff.mp p
        exact ⟨f,st,n,(frontier_exact655 _ _ _).mp fr,mark,
          (upper_static_exact655 _ _ _ _).mp sr,of_decide_eq_true clean,recv,
          (bare_nominal_exact658 _ _ _ _).mp last⟩
      · contradiction
    · contradiction
  · rintro ⟨f,st,n,fr,mark,sr,clean,recv,w⟩
    simp [readBareGap,(frontier_exact655 _ _ _).mpr fr,(upper_static_exact655 _ _ _ _).mpr sr,
      recv,mark,clean,(bare_nominal_exact658 _ _ _ _).mpr w]

theorem authored_bare_gap_excluded_from_old_upper658 {files : List OriginalFile}
    {q : OriginalOccurrence} {b : BareNominal} (h : BareGapWritten files q b) :
    runFinalView655 files q = none := by
  obtain ⟨f,st,n,fr,marker,scope,clean,term,w⟩ := h
  exact C657Fallback.marked_upper_without_written_member657 fr marker scope clean
    (bare_nominal_has_no_existing_upper_choice658 term w)

#print axioms bare_nominal_exact658
#print axioms bare_nominal_has_no_existing_upper_choice658
#print axioms bare_gap_exact658
#print axioms authored_bare_gap_excluded_from_old_upper658
end C658Bare
