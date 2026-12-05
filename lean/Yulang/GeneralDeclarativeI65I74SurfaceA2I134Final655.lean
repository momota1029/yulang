import Yulang.GeneralDeclarativeI65I74SurfaceA2I134DelayDictionary655

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

open C653 C654 I125Upper643 I133

def OptionalGeneratedDictionaryWritten655 (files : List OriginalFile) (q : OriginalOccurrence)
    (r : MixedRoleResult655) : Option GeneratedDictionary655 → Prop
  | some d => GeneratedDictionaryWritten655 files q r d
  | none => ∀ d, ¬ GeneratedDictionaryWritten655 files q r d

theorem optional_generated_dictionary_exact655 (files : List OriginalFile) (q : OriginalOccurrence)
    (r : MixedRoleResult655) (out : Option GeneratedDictionary655) :
    readGeneratedDictionary655 files q r = out ↔
      OptionalGeneratedDictionaryWritten655 files q r out := by
  cases out with
  | some d => exact generated_dictionary_exact655 _ _ _ _
  | none =>
    constructor
    · intro h d auth
      have found := (generated_dictionary_exact655 _ _ _ _).mpr auth
      rw [h] at found
      contradiction
    · intro no
      cases h : readGeneratedDictionary655 files q r with
      | none => rfl
      | some d => exact False.elim (no d ((generated_dictionary_exact655 _ _ _ _).mp h))

structure FinalView655 where
  ruling : StitchedAnswer655
  generatedDictionary : Option GeneratedDictionary655
  deriving DecidableEq, Repr

def runFinalView655 (files : List OriginalFile) (q : OriginalOccurrence) : Option FinalView655 := do
  let r ← runStitched655 files q
  match r with
  | .prior _ => return ⟨r,none⟩
  | .delayed e => return ⟨r,readGeneratedDictionary655 files q e⟩

def FinalViewWritten655 (files : List OriginalFile) (q : OriginalOccurrence) (out : FinalView655) : Prop :=
  StitchedWritten655 files q out.ruling ∧
    match out.ruling with
    | .prior _ => out.generatedDictionary = none
    | .delayed e => OptionalGeneratedDictionaryWritten655 files q e out.generatedDictionary

theorem final_view_exact655 (files : List OriginalFile) (q : OriginalOccurrence) (out : FinalView655) :
    runFinalView655 files q = some out ↔ FinalViewWritten655 files q out := by
  constructor
  · intro rd
    obtain ⟨r,rr,rest⟩ := Option.bind_eq_some_iff.mp rd
    have actual := (stitched_exact655 _ _ _).mp rr
    cases r with
    | prior r =>
      cases Option.some.inj rest
      exact ⟨actual,rfl⟩
    | delayed e =>
      cases Option.some.inj rest
      exact ⟨actual,(optional_generated_dictionary_exact655 _ _ _ _).mp rfl⟩
  · cases out with
    | mk ruling dictionary =>
      rintro ⟨auth,read⟩
      have selected := (stitched_exact655 _ _ _).mpr auth
      cases ruling with
      | prior p =>
        have eq : dictionary = none := read
        cases eq
        simp [runFinalView655,selected]
      | delayed e =>
        have found := (optional_generated_dictionary_exact655 files q e dictionary).mpr read
        simp [runFinalView655,selected,found]

def checkFinalView655 (files : List OriginalFile) (q : OriginalOccurrence)
    (p : FinalView655) : Bool :=
  decide (runFinalView655 files q = some p)

theorem checked_final_view_exact655 (files : List OriginalFile) (q : OriginalOccurrence)
    (p : FinalView655) :
    checkFinalView655 files q p = true ↔ FinalViewWritten655 files q p := by
  simp only [checkFinalView655,decide_eq_true_eq,final_view_exact655]

theorem dictionary_does_not_change_ruling655 (files : List OriginalFile) (q : OriginalOccurrence) :
    (runFinalView655 files q).map (·.ruling) = runStitched655 files q := by
  cases rd : runStitched655 files q with
  | none => simp [runFinalView655,rd]
  | some out => cases out <;> simp [runFinalView655,rd]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655
