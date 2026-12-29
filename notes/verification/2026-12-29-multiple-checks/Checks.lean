import Std

/- Only the success of every check can be published. Otherwise the
   original evaluator is responsible for choosing which error to report. -/
namespace Checks

variable {α β : Type} (xs : List α) (checks : List (α → Bool))

theorem transpose :
    xs.all (fun x => checks.all (fun p => p x)) =
      checks.all (fun p => xs.all (fun x => p x)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  exact ⟨fun h p hp x hx => h x hx p hp, fun h x hx p hp => h p hp x hx⟩

theorem replay (finish original : β)
    (ok : xs.all (fun x => checks.all (fun p => p x)) = true → finish = original) :
    (if checks.all (fun p => xs.all (fun x => p x)) then finish else original) = original := by
  rw [← transpose xs checks]
  split
  · exact ok ‹_›
  · rfl

#print axioms transpose
#print axioms replay

end Checks
