import Fresh.ScriptRowPermissions

/-! §7.3. A consumer may forward a request of its argument computation.
    Release applies to those occurrences that reach its result, independently
    of any equal operation originating in the consumer. -/
namespace Fresh.Effect.ScriptRows.Composition
variable {n : Nat}

/-- A result with its origin retained until the caller's boundary. -/
inductive Occurrence (n : Nat) where
  | direct (x : Mark n)
  | argument (x : Mark (n+1))

def discharge : Occurrence n → Mark n
  | .direct x => x
  | .argument x => release x

def result (d : Occurrence n → Prop) : Row n :=
  fun x => ∃ y, d y ∧ discharge y = x

theorem conditional (d : Occurrence n → Prop) (x : Mark n) :
    result d x ↔ d (.direct x) ∨ ∃ y, d (.argument y) ∧ release y = x := by
  constructor
  · rintro ⟨y,h,rfl⟩
    cases y with
    | direct _ => exact Or.inl h
    | argument y => exact Or.inr ⟨y,h,rfl⟩
  · rintro (h|⟨y,h,rfl⟩)
    · exact ⟨_,h,rfl⟩
    · exact ⟨_,h,rfl⟩

def consume (p : Permission) (e d : Row n) (pass : Mark (n+1) → Prop) :
    Occurrence n → Prop
  | .direct x => d x
  | .argument y => (∃ x, e x ∧ admit p x = y) ∧ pass y

theorem exact (p : Permission) (e d : Row n) (pass : Mark (n+1) → Prop) (x : Mark n) :
    result (consume p e d pass) x ↔ d x ∨ (e x ∧ pass (admit p x)) := by
  rw [conditional]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨y,⟨⟨z,h,rfl⟩,ok⟩,eq⟩
    rw [release_admit] at eq
    subst x
    exact ⟨h,ok⟩
  · exact fun h => ⟨_,⟨⟨_,h.1,rfl⟩,h.2⟩,release_admit _ _⟩

theorem strict (p : Permission) (e d : Row n) :
    result (consume p e d (fun _ => True)) = join d e := by
  funext x
  simp [exact,join]

theorem handler (p : Permission) (e d : Row n) (k : Key) (x : Mark n) :
    result (consume p e d (· ≠ raw k)) x ↔
      d x ∨ (e x ∧ ¬ (x = raw k ∧ p.allows k = true)) := by
  simp [exact,ne_eq,admit_raw]

theorem captured (p : Permission) (e d : Row n) (k : Key) (h : p.allows k = true) :
    result (consume p e d (· ≠ raw k)) (raw k) ↔ d (raw k) := by
  simp [handler,h]

theorem twice (p : Permission) (e : Row n) (pass : Mark (n+1) → Prop) :
    result (consume p e e pass) = e := by
  funext x
  apply propext
  rw [exact]
  exact ⟨fun h => h.elim id And.left, Or.inl⟩

end Fresh.Effect.ScriptRows.Composition
