import Yulang.GeneralDeclarativeI65I74I107RawCentreOrdinalPath555
import Yulang.GeneralDeclarativeI65I74I107CentreRebindingBoundary555

namespace Yulang.I107FixedGoals550

open GeneralDeclarativeI65 (Request State)
open GeneralDeclarations (Declaration)

def readPairedSourceCentre555 (s : State) (q : Request) (d : Declaration)
    (j : Nat) (left right : List Nat) : Option (Nat × Nat) := do
  let arg ← q.demand.arguments[j]?
  let head ← d.head[j]?
  let path ← readSourceUnaryPattern555 head
  let low ← readRawCentrePath555 s.current.ordinary arg.lower path.1 left
  let high ← readRawCentrePath555 s.current.ordinary arg.upper path.1 right
  if low = high then some (path.2,low) else none

def IsPairedRawCentre555 (s : State) (q : Request) (d : Declaration)
    (j : Nat) (left right : List Nat) (binder centre : Nat) : Prop :=
  ∃ arg head keys,
    q.demand.arguments[j]? = some arg ∧ d.head[j]? = some head ∧
    readSourceUnaryPattern555 head = some (keys,binder) ∧
    HasRawCentrePath555 s.current.ordinary arg.lower keys left centre ∧
    HasRawCentrePath555 s.current.ordinary arg.upper keys right centre

theorem paired_source_read_matches_the_actual_binder_and_the_shared_raw_child555
    (s : State) (q : Request) (d : Declaration) (j : Nat)
    (left right : List Nat) (name centre : Nat) :
    readPairedSourceCentre555 s q d j left right = some (name,centre) ↔
      IsPairedRawCentre555 s q d j left right name centre := by
  constructor
  · intro valid
    cases hA : q.demand.arguments[j]? with
    | none => simp [readPairedSourceCentre555,hA] at valid
    | some arg =>
      cases hH : d.head[j]? with
      | none => simp [readPairedSourceCentre555,hA,hH] at valid
      | some head =>
        cases hK : readSourceUnaryPattern555 head with
        | none => simp [readPairedSourceCentre555,hA,hH,hK] at valid
        | some p =>
          obtain ⟨keys,binder⟩ := p
          cases hL : readRawCentrePath555 s.current.ordinary arg.lower keys left with
          | none => simp [readPairedSourceCentre555,hA,hH,hK,hL] at valid
          | some lo =>
            cases hR : readRawCentrePath555 s.current.ordinary arg.upper keys right with
            | none => simp [readPairedSourceCentre555,hA,hH,hK,hL,hR] at valid
            | some hi =>
              by_cases same : lo = hi
              · subst hi
                have result : (binder,lo) = (name,centre) := by
                  simpa [readPairedSourceCentre555,hA,hH,hK,hL,hR] using valid
                cases result
                exact ⟨arg,head,keys,hA,hH,hK,
                  (the_raw_centre_path_accepts_exactly_its_written_child_and_cannot_skip_a_position555 _ _ _ _ _).mp hL,
                  (the_raw_centre_path_accepts_exactly_its_written_child_and_cannot_skip_a_position555 _ _ _ _ _).mp hR⟩
              · simp [readPairedSourceCentre555,hA,hH,hK,hL,hR,same] at valid
  · rintro ⟨arg,head,keys,hA,hH,hK,lo,hi⟩
    have hL := (the_raw_centre_path_accepts_exactly_its_written_child_and_cannot_skip_a_position555 _ _ _ _ _).mpr lo
    have hR := (the_raw_centre_path_accepts_exactly_its_written_child_and_cannot_skip_a_position555 _ _ _ _ _).mpr hi
    simp [readPairedSourceCentre555,hA,hH,hK,hL,hR]

namespace OriginalCapture35Fixture555
open Yulang.G20OriginalEnd534.ActualRawThree

theorem actual_six_raw_rows_identify_binder8_and_centre35_and_reject_wrong_order555 :
    readPairedSourceCentre555 s root decl 0 [0,1,2] [3,4,5] = some (8,35) ∧
    readPairedSourceCentre555 s root decl 0 [0,2,1] [3,4,5] = none ∧
    readPairedSourceCentre555 s root decl 0 [0,1,2] [0,1,2] = none ∧
    readPairedSourceCentre555 s root decl 0 [0,1] [3,4] = none ∧
    readPairedSourceCentre555 s root decl 1 [0,1,2] [3,4,5] = none := by
  decide +kernel

theorem raw_source_has_centre35_even_though_rebound31_can_rebuild_the_old_declared_read555 :
    IsPairedRawCentre555 s root decl 0 [0,1,2] [3,4,5] 8 gap.center ∧
    ¬ IsPairedRawCentre555 s root decl 0 [0,1,2] [3,4,5] 8 (copyAt31_555 8).center ∧
    Nonempty (GeneralDeclarativeI65.SourceHead s root decl) := by
  have at35 := actual_six_raw_rows_identify_binder8_and_centre35_and_reject_wrong_order555.1
  refine ⟨(paired_source_read_matches_the_actual_binder_and_the_shared_raw_child555 _ _ _ _ _ _ _ _).mp at35,?_,
    ⟨originalDeclaredHeadWithTheWrittenDeepReadsButAt31_555⟩⟩
  intro wrong
  have at31 := (paired_source_read_matches_the_actual_binder_and_the_shared_raw_child555 _ _ _ _ _ _ _ _).mpr wrong
  have eq := Option.some.inj (at35.symm.trans at31)
  have n := congrArg Prod.snd eq
  contradiction

end OriginalCapture35Fixture555
end Yulang.I107FixedGoals550
