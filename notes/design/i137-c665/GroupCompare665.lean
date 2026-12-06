import ObserverGroup665
import RecoveryOrdinal665

namespace Dots.I137.C665.ErrorRun
open I137Observer662

/-- Full read-only comparison is insensitive to successful coalescing of
one correctly formed run. A missing/duplicate anchor still rejects, and
the actual unique binding ordinal, not a guessed one, supplies the test. -/
theorem compare_fuse_run {a b : Nat} {ps : List Range} (run : Run a b ps)
    (head tail : List Recovery) (target : Range) (ht : target.lo < target.hi)
    (bs : List Binding) (frame : Option Nat) (wanted : Three) :
    compare (span target) bs (some (head ++ [asRecord frame ⟨a,b⟩] ++ tail)) wanted =
    compare (span target) bs (some (head ++ ps.map (asRecord frame) ++ tail)) wanted := by
  unfold I137Observer662.compare
  cases h : bs.filter (fun b => b.myByte == (span target).lo) with
  | nil => rfl
  | cons bind rest =>
    cases rest with
    | cons _ _ => rfl
    | nil =>
      exact congrArg (fun accepted => (extract bind == some wanted) && accepted)
        (fuse_consecutive_safe run head tail target ht bind.rootOrd frame)

/-- An unavailable projection rejects, even if positive fragments would
have been geometrically safe; no fallback to a successful empty list. -/
theorem compare_none_unconditionally_rejects (target : Span) (bs : List Binding)
    (wanted : Three) :
    compare target bs none wanted = false := by
  unfold I137Observer662.compare
  cases bs.filter (fun b => b.myByte == target.lo) with
  | nil => rfl
  | cons b bs =>
    cases bs with
    | nil => simp [recoverySafe]
    | cons c cs => rfl

#print axioms compare_fuse_run
#print axioms compare_none_unconditionally_rejects
end Dots.I137.C665.ErrorRun
