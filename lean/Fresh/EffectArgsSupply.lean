import Fresh.EffectArgsApply

namespace Fresh.Effect.Branch.Regular.Nested.Args
variable {A : Type}

/-- Independent rules for choosing the record argument. The inserted
    record must be accepted by every field of the parameter pattern. -/
inductive Supplies (ps : Pattern A) (view : A → View A) : Call A → Input A → Prop
  | named {xs} : names xs ≠ [] →
      Supplies ps view (.c xs) ⟨.fixed (fields (names xs)),positions xs⟩
  | explicit {a xs d} : view a = .record d →
      Supplies ps view (.c ((a :: xs).map Arg.pos)) ⟨d,xs⟩
  | insert {a xs} : view a = .other → (∀ p ∈ ps, p.fallback.isSome = true) →
      Supplies ps view (.c ((a :: xs).map Arg.pos)) ⟨.fixed empty,a :: xs⟩
  | direct {a xs d} : view a = .record d → Supplies ps view (.direct (a :: xs)) ⟨d,xs⟩

theorem all_pos (xs : List (Arg A)) (h : names xs = []) : xs = (positions xs).map Arg.pos := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases a with
    | named => contradiction
    | pos x => exact congrArg (Arg.pos x :: ·) (ih h)

theorem prepare_exact (ps : Pattern A) (view call i) :
    prepare ps view call = .ready i ↔ Supplies ps view call i := by
  constructor
  · intro h
    cases call with
    | direct xs =>
      cases xs with
      | nil => contradiction
      | cons x xs =>
        rw [prepare,takeRecord] at h
        cases e : view x <;> simp [e] at h
        cases h
        exact .direct e
    | c xs =>
      by_cases hns : names xs = []
      · rw [all_pos xs hns] at h ⊢
        cases hp : positions xs with
        | nil => rw [hp] at h; contradiction
        | cons a xs =>
          rw [hp,by_position] at h
          cases e : view a <;> simp only [e] at h
          · contradiction
          · split at h
            next ok =>
              cases h
              exact .insert e (List.all_eq_true.mp ok)
            next => contradiction
          · cases h; exact .explicit e
      · rw [named ps view xs hns] at h
        cases h
        exact .named hns
  · intro h
    cases h with
    | named h => exact named _ _ _ h
    | explicit e => rw [by_position,e]
    | insert e ok =>
      have o : Pattern.optional ps = true := List.all_eq_true.mpr ok
      rw [by_position,e]
      simp [o]
    | direct e => rw [prepare,takeRecord,e]

end Fresh.Effect.Branch.Regular.Nested.Args
