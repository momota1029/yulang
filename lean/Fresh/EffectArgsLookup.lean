import Fresh.EffectArgsRecord

namespace Fresh.Effect.Branch.Regular.Nested.Args.Shape
variable {A : Type}

/-- Inspecting a label commutes with arbitrary spreads and alternatives.
    In the present case the later spread still needs an inhabitant. -/
theorem exact (d : Shape A) (x a) :
    a ∈ d.choices x ↔ ∃ v, d.Has v ∧ v x = a := by
  induction d generalizing a with
  | row f =>
    rw [choices,Field.exact]
    constructor
    · intro h
      refine ⟨fun i => if i = x then a else (f i).witness,?_,by simp⟩
      intro i
      by_cases e : i = x
      · subst i; simpa using h
      · simpa [e] using (f i).realized
    · rintro ⟨v,h,rfl⟩
      exact h x
  | alt l r il ir =>
    simp only [choices,List.mem_append,il,ir,Has,or_and_right,exists_or]
  | merge l r il ir =>
    rw [choices,List.mem_flatMap]
    constructor
    · rintro ⟨z,h,k⟩
      obtain ⟨v,m,e⟩ := (il z).mp h
      cases z with
      | none =>
        obtain ⟨w,n,rfl⟩ := (ir a).mp k
        exact ⟨_,⟨v,w,m,n,rfl⟩,by simp [overlay,e]⟩
      | some b =>
        obtain ⟨w,n⟩ := r.inhabited
        have eq := List.mem_singleton.mp k
        exact ⟨_,⟨v,w,m,n,rfl⟩,by simp [overlay,e,eq]⟩
    · rintro ⟨_,⟨v,w,m,n,rfl⟩,rfl⟩
      refine ⟨v x,(il _).mpr ⟨v,m,rfl⟩,?_⟩
      unfold overlay
      cases v x with
      | none => exact (ir _).mpr ⟨w,n,rfl⟩
      | some => exact .head _

theorem fixed_choices (r : Row A) (x a) :
    a ∈ (fixed r).choices x ↔ r x = a := by
  simp [exact,fixed_exact]

theorem merged (l r : Shape A) (x a) :
    a ∈ (merge l r).choices x ↔
      (a ≠ none ∧ a ∈ l.choices x) ∨ (none ∈ l.choices x ∧ a ∈ r.choices x) := by
  rw [choices,List.mem_flatMap]
  constructor
  · rintro ⟨z,h,b⟩
    cases z with
    | none => exact .inr ⟨h,b⟩
    | some =>
      cases List.mem_singleton.mp b
      exact .inl ⟨by simp,h⟩
  · rintro (⟨e,h⟩|⟨h,k⟩)
    · cases a with
      | none => contradiction
      | some => exact ⟨_,h,.head _⟩
    · exact ⟨_,h,k⟩

theorem default_field (slots : Nat → A) (x : Nat) (b : A) :
    ((unknown slots).merge (fixed (single x b))).choices x = [some b,some (slots x)] := by
  simp [choices,unknown,fixed,single,Field.options]

theorem hidden (x : Nat) (b : A) (rest : Shape A) :
    ((fixed (single x b)).merge rest).choices x = [some b] := by
  simp [choices,fixed,single,Field.options]

end Fresh.Effect.Branch.Regular.Nested.Args.Shape
