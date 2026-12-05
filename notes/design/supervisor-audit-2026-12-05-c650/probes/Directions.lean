import Yulang.GeneralDeclarativeI65I74SurfaceA2I133Proof650
import Yulang.GeneralDeclarativeI65I74SurfaceA2I133FullInert650

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133

set_option maxHeartbeats 80000

private def entry : OriginalFile := ⟨"e.yu", (include_str "../fixtures/kernel-entry.yu").toUTF8⟩
private def missing : OriginalFile := ⟨"sub.yu", (include_str "../fixtures/kernel-missing.yu").toUTF8⟩
private def correct : OriginalFile := ⟨"sub.yu", (include_str "../fixtures/kernel-correct.yu").toUTF8⟩
private def bystander : OriginalFile := ⟨"z", (include_str "../fixtures/kernel-bystander.yu").toUTF8⟩
private def call : OriginalOccurrence := ⟨"e.yu",4⟩
private def bad : List OriginalFile := [entry,missing,bystander]
private def cleanMethods : List OriginalFile := [entry,correct,bystander]

private def fault : MethodFault :=
  ⟨.missing,⟨"R",⟨"e.yu",1,15,16⟩⟩,⟨"R",⟨"sub.yu",0,8,9⟩⟩,
    ⟨"m",⟨"e.yu",1,31,32⟩⟩,⟨"m",⟨"e.yu",1,31,32⟩⟩⟩

/-- Test all of the implications on the true diagnostic branch of the fixed proposition. -/
theorem independent_true_direction
    (scanBad : readMethodFaults bad call = some [fault]) :
    ∃ p s, StaticWritten bad call p s ∧
      (CleanSourceWritten p ∨ ∃ d, MethodFaultWritten s d) ∧
      ∃ o, ResultWritten650 bad call o ∧ checkPilot650 bad call o = true := by
  obtain ⟨p,s,hs,mem⟩ := static_read_reverse _ _ _ scanBad
  have written : MethodFaultWritten s fault := (mem fault).mp (by simp)
  have main := scoped_loaded_method_static_holds650 bad call
  obtain ⟨o,_,checked⟩ := (main.1 p s hs).mp (Or.inr ⟨fault,written⟩)
  have reverse := main.2 o checked
  exact ⟨p,s,hs,(main.1 p s hs).mpr ⟨o,reverse,checked⟩,o,reverse,checked⟩

/-- The static premise holds here. With zero method faults and no old
authored source, the iff has two false sides, and all proposed outputs fail. -/
theorem independent_false_direction
    (scanClean : readMethodFaults cleanMethods call = some [])
    (noOldAnswer : runPilot648 cleanMethods call = none) :
    ∃ p s, StaticWritten cleanMethods call p s ∧
      ¬ (CleanSourceWritten p ∨ ∃ d, MethodFaultWritten s d) ∧
      ¬ (∃ o, ResultWritten650 cleanMethods call o ∧ checkPilot650 cleanMethods call o = true) ∧
      (∀ o, checkPilot650 cleanMethods call o = false) := by
  obtain ⟨p,s,hs,_⟩ := static_read_reverse _ _ _ scanClean
  have noNew : runPilot650 cleanMethods call = none := by
    simp [runPilot650,scanClean,noOldAnswer]
  have noCheck (o : Pilot650) : checkPilot650 cleanMethods call o = false := by
    simp [checkPilot650,noNew]
  have noResult : ¬ ∃ o, ResultWritten650 cleanMethods call o ∧
      checkPilot650 cleanMethods call o = true := by
    rintro ⟨o,_,checked⟩
    simp [noCheck o] at checked
  have forward := ((scoped_loaded_method_static_holds650 cleanMethods call).1 p s hs).mp
  exact ⟨p,s,hs,fun authored => noResult (forward authored),noResult,noCheck⟩

/-- The iff can be exported with only files and occurrence as parameters.
The written projection and roster are internal witnesses on either side. -/
theorem independent_input_only_iff (files : List OriginalFile) (q : OriginalOccurrence) :
    (∃ p s, StaticWritten files q p s ∧
      (CleanSourceWritten p ∨ ∃ d, MethodFaultWritten s d)) ↔
    (∃ o, ResultWritten650 files q o ∧ checkPilot650 files q o = true) := by
  have both := (scoped_loaded_method_static_holds650 files q).1
  constructor
  · rintro ⟨p,s,written,domain⟩
    exact (both p s written).mp domain
  · rintro ⟨o,result,checked⟩
    have roster : ∃ p s, StaticWritten files q p s := by
      cases o with
      | staticRejected ds =>
        obtain ⟨p,s,written,_⟩ := result
        exact ⟨p,s,written⟩
      | resolved old =>
        obtain ⟨p,s,_,_,_,written,_⟩ := result
        exact ⟨p,s,written⟩
    obtain ⟨p,s,written⟩ := roster
    exact ⟨p,s,written,(both p s written).mpr ⟨o,result,checked⟩⟩

private def garbage : ByteArray := ByteArray.mk #[255,254,192,10]

/-- The changed payload belongs to an existing file. Both theorems preserve
a concrete, nonempty diagnostic rather than an absent result. -/
theorem independent_noninterference
    (scanBad : readMethodFaults bad call = some [fault]) :
    readMethodFaults (replacePayload bad "z" garbage) call = some [fault] ∧
    runPilot650 (replacePayload bad "z" garbage) call = some (.staticRejected [fault]) := by
  obtain ⟨p,s,hs,_⟩ := static_read_reverse _ _ _ scanBad
  obtain ⟨e,he,hp⟩ := hs.1
  have outside : "z" ≠ call.path ∧ ∀ c ∈ e.children, "z" ≠ c.name ++ ".yu" := by
    refine ⟨by decide,?_⟩
    intro c _ equal
    have len := congrArg String.length equal
    rw [String.length_append] at len
    change 1 = c.name.length + 3 at len
    omega
  constructor
  · rw [replace_unloaded_static_equal650 _ _ _ _ _ _ _ he hp hs.2.1 outside, scanBad]
  · rw [replace_unloaded_full_pilot_equal650 _ _ _ _ _ _ _ he hp hs.2.1 outside]
    simp [runPilot650,scanBad]

#print axioms independent_true_direction
#print axioms independent_false_direction
#print axioms independent_noninterference
#print axioms independent_input_only_iff

/-- The exact premises of the typed applications use the fixture bytes
embedded with `include_str` and are replayed by the elaborator executable. -/
def replayDirections : IO Unit := do
  unless readMethodFaults bad call == some [fault] do
    throw (IO.userError ("true-side premise: " ++ reprStr (readMethodFaults bad call)))
  unless readMethodFaults cleanMethods call == some [] &&
      (runPilot648 cleanMethods call).isNone do
    throw (IO.userError "false-side premises")
  unless bystander.bytes != garbage &&
      (replacePayload bad "z" garbage).map (·.path) == bad.map (·.path) &&
      ((replacePayload bad "z" garbage)[2]?).any (fun f => f.bytes == garbage) do
    throw (IO.userError "unloaded payload did not change")
  IO.println "PASS exact literal premises of true, false and unloaded theorem applications"

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133

def main : IO Unit :=
  Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.replayDirections
