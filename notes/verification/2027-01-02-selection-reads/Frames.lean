/-! Append to SelectionJoins from the earlier product selection check. -/
namespace SelectionJoins

variable {S K A : Type} (test : Nat → S → Option Bool)

-- The tail is consulted only after every test of the prefix has failed.
-- A missing test in a taken prefix cannot be repaired by the suffix.
theorem append_exact (s : S) (first last : List (Nat × K)) (fallback : K) :
    choose test fallback s (first ++ last) =
      (choose test none s (first.map fun (g,k) => (g, some k))).bind
        (fun hit => match hit with
          | some x => some x
          | none => choose test fallback s last) := by
  induction first with
  | nil => rfl
  | cons row rest ih =>
    obtain ⟨g,k⟩ := row
    simp only [List.cons_append, List.map_cons, choose]
    cases test g s with
    | none => rfl
    | some b => cases b with
      | true => rfl
      | false => exact ih

-- Reconstruct a product with the common fields after selecting its
-- variable field. The arms are thunks and the unchosen arm may fail.
theorem field_exact (build : A → K) (yes no : Unit → Option A) (guard : Bool) :
    (if guard then (yes ()).map build else (no ()).map build) =
      (if guard then yes () else no ()).map build := by
  cases guard <;> rfl

#print axioms append_exact
#print axioms field_exact
end SelectionJoins
